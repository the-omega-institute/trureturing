/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From0600/Orbit4At876N12Extra
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 876 through 887. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At876N12Extra

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code876 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 2, 2, 2, 2].get⟩

private def adj876 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3, 6], [5, 8, 10], [1, 5], [7, 9, 11], [2, 3], [1, 7], [4, 6], [2, 9], [4, 8], [2, 11], [4, 10]]

private def witness876 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 1), (5, 1), (5, 1), (5, 1), (5, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (4, 1), (4, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (3, 2), (1, 1), (4, 1), (4, 2), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (4, 1)], #v[(4, 1), (3, 1), (3, 2), (4, 1), (0, 1), (4, 2), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (4, 2), (0, 1), (3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1)], #v[(2, 1), (1, 1), (4, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (3, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (4, 2), (3, 1), (1, 1), (4, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(5, 1), (4, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled876 : Vector Nat 12 := #v[0, 32, 30, 22, 30, 24, 22, 24, 10, 10, 10, 10]

private theorem bfs876 : bfsCheck 12 (adjData adj876) (witnessData witness876) = true := Eq.refl true

private theorem scores876 : scoresCheck 12 2 (witnessData witness876) scaled876.toList = true := Eq.refl true

private theorem margin876 : marginCheck 12 (adjData adj876) scaled876.toList = true := Eq.refl true

private def vertices876 : Vector code876.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code876.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code876.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code876.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code876.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code876.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code876.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code876.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code876.extra 4))⟩]

private def edges876 : List (code876.Vertex × code876.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code876.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code876.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code876.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code876.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code876.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code876.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code876.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code876.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code876.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code876.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code876.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code876.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code876.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code876.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code876.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code876.extra 4))⟩, Sum.inl 3)]

private theorem increasing876 : MostafaCompact.increasing (vertices876.toList.map (vertexKey code876)) = true := Eq.refl true

private theorem verticesChecked876 : (letI := codeOrder code876; vertexVector code876.Vertex) = vertices876 :=
  vertexVector_of_increasing code876 vertices876 increasing876

private theorem edgesChecked876 : ((orderedEdges code876) == edges876) = true := Eq.refl true

private theorem adjRaw876 : ((predecessorsFrom code876 vertices876 edges876).toList == adj876.toList) = true := Eq.refl true

private theorem adjChecked876 : (letI := codeOrder code876; indexedPredecessors code876.graph) = adj876 := by
  rw [← predecessorsFrom_eq, verticesChecked876, beq_iff_eq.mp edgesChecked876]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw876)

private theorem serial876 : serialCode code876 = [16, 290, 306, 562, 562] := Eq.refl [16, 290, 306, 562, 562]

private theorem decoded876 : decodeKey 4 [16, 290, 306, 562, 562] = some code876 := by
  rw [← serial876]
  exact decodeKey_serial code876 (by decide) (by decide +kernel)

private def code877 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 2, 3, 0, 3].get⟩

private def adj877 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3, 6], [4, 5, 9], [1, 5], [2, 8, 11], [2, 3], [1, 7], [6, 8], [4, 7], [2, 10], [9, 11], [4, 10]]

private def witness877 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 2), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 2)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 2), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 2)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (4, 1)], #v[(5, 2), (4, 2), (1, 1), (3, 1), (0, 1), (2, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (4, 2), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (5, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (4, 2), (1, 1), (0, 1), (1, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 2), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (2, 1), (4, 1), (1, 1), (3, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled877 : Vector Nat 12 := #v[0, 30, 40, 25, 36, 29, 16, 19, 23, 10, 2, 8]

private theorem bfs877 : bfsCheck 12 (adjData adj877) (witnessData witness877) = true := Eq.refl true

private theorem scores877 : scoresCheck 12 2 (witnessData witness877) scaled877.toList = true := Eq.refl true

private theorem margin877 : marginCheck 12 (adjData adj877) scaled877.toList = true := Eq.refl true

private def vertices877 : Vector code877.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code877.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code877.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code877.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code877.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code877.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code877.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code877.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code877.extra 4))⟩]

private def edges877 : List (code877.Vertex × code877.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code877.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code877.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code877.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code877.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code877.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code877.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code877.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code877.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code877.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code877.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code877.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code877.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code877.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code877.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code877.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code877.extra 4))⟩, Sum.inl 3)]

private theorem increasing877 : MostafaCompact.increasing (vertices877.toList.map (vertexKey code877)) = true := Eq.refl true

private theorem verticesChecked877 : (letI := codeOrder code877; vertexVector code877.Vertex) = vertices877 :=
  vertexVector_of_increasing code877 vertices877 increasing877

private theorem edgesChecked877 : ((orderedEdges code877) == edges877) = true := Eq.refl true

private theorem adjRaw877 : ((predecessorsFrom code877 vertices877 edges877).toList == adj877.toList) = true := Eq.refl true

private theorem adjChecked877 : (letI := codeOrder code877; indexedPredecessors code877.graph) = adj877 := by
  rw [← predecessorsFrom_eq, verticesChecked877, beq_iff_eq.mp edgesChecked877]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw877)

private theorem serial877 : serialCode code877 = [16, 290, 307, 560, 563] := Eq.refl [16, 290, 307, 560, 563]

private theorem decoded877 : decodeKey 4 [16, 290, 307, 560, 563] = some code877 := by
  rw [← serial877]
  exact decodeKey_serial code877 (by decide) (by decide +kernel)

private def code878 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 2, 3, 1, 2].get⟩

private def adj878 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3, 6], [5, 9, 10], [1, 5], [8, 9, 11], [2, 3], [1, 7], [6, 8], [4, 7], [2, 4], [2, 11], [4, 10]]

private def witness878 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (6, 2)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 2)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (4, 1), (0, 1), (3, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (0, 1), (3, 1), (4, 1), (4, 1), (2, 1), (2, 1), (3, 1)], #v[(2, 1), (1, 1), (4, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (3, 1), (4, 1), (1, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (4, 1), (3, 1), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (5, 2), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (2, 1), (4, 1), (1, 1), (3, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled878 : Vector Nat 12 := #v[0, 33, 31, 25, 27, 27, 20, 21, 23, 12, 8, 7]

private theorem bfs878 : bfsCheck 12 (adjData adj878) (witnessData witness878) = true := Eq.refl true

private theorem scores878 : scoresCheck 12 2 (witnessData witness878) scaled878.toList = true := Eq.refl true

private theorem margin878 : marginCheck 12 (adjData adj878) scaled878.toList = true := Eq.refl true

private def vertices878 : Vector code878.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code878.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code878.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code878.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code878.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code878.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code878.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code878.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code878.extra 4))⟩]

private def edges878 : List (code878.Vertex × code878.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code878.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code878.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code878.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code878.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code878.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code878.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code878.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code878.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code878.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code878.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code878.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code878.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code878.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code878.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code878.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code878.extra 4))⟩, Sum.inl 3)]

private theorem increasing878 : MostafaCompact.increasing (vertices878.toList.map (vertexKey code878)) = true := Eq.refl true

private theorem verticesChecked878 : (letI := codeOrder code878; vertexVector code878.Vertex) = vertices878 :=
  vertexVector_of_increasing code878 vertices878 increasing878

private theorem edgesChecked878 : ((orderedEdges code878) == edges878) = true := Eq.refl true

private theorem adjRaw878 : ((predecessorsFrom code878 vertices878 edges878).toList == adj878.toList) = true := Eq.refl true

private theorem adjChecked878 : (letI := codeOrder code878; indexedPredecessors code878.graph) = adj878 := by
  rw [← predecessorsFrom_eq, verticesChecked878, beq_iff_eq.mp edgesChecked878]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw878)

private theorem serial878 : serialCode code878 = [16, 290, 307, 561, 562] := Eq.refl [16, 290, 307, 561, 562]

private theorem decoded878 : decodeKey 4 [16, 290, 307, 561, 562] = some code878 := by
  rw [← serial878]
  exact decodeKey_serial code878 (by decide) (by decide +kernel)

private def code879 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 2, 4, 0, 2].get⟩

private def adj879 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3, 6], [4, 5, 10], [1, 5], [2, 9, 11], [2, 3], [1, 7], [6, 8], [7, 9], [4, 8], [2, 11], [4, 10]]

private def witness879 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (6, 2)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 2)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 2)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 2)], #v[(2, 1), (1, 1), (4, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (5, 1)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (3, 1), (4, 1), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 2), (2, 1), (5, 1), (5, 2), (4, 2), (3, 2), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (2, 2), (4, 2), (1, 1), (3, 2), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled879 : Vector Nat 12 := #v[0, 34, 36, 28, 31, 30, 18, 18, 20, 22, 5, 4]

private theorem bfs879 : bfsCheck 12 (adjData adj879) (witnessData witness879) = true := Eq.refl true

private theorem scores879 : scoresCheck 12 2 (witnessData witness879) scaled879.toList = true := Eq.refl true

private theorem margin879 : marginCheck 12 (adjData adj879) scaled879.toList = true := Eq.refl true

private def vertices879 : Vector code879.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code879.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code879.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code879.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code879.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code879.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code879.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code879.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code879.extra 4))⟩]

private def edges879 : List (code879.Vertex × code879.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code879.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code879.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code879.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code879.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code879.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code879.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code879.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code879.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code879.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code879.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code879.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code879.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code879.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code879.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code879.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code879.extra 4))⟩, Sum.inl 3)]

private theorem increasing879 : MostafaCompact.increasing (vertices879.toList.map (vertexKey code879)) = true := Eq.refl true

private theorem verticesChecked879 : (letI := codeOrder code879; vertexVector code879.Vertex) = vertices879 :=
  vertexVector_of_increasing code879 vertices879 increasing879

private theorem edgesChecked879 : ((orderedEdges code879) == edges879) = true := Eq.refl true

private theorem adjRaw879 : ((predecessorsFrom code879 vertices879 edges879).toList == adj879.toList) = true := Eq.refl true

private theorem adjChecked879 : (letI := codeOrder code879; indexedPredecessors code879.graph) = adj879 := by
  rw [← predecessorsFrom_eq, verticesChecked879, beq_iff_eq.mp edgesChecked879]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw879)

private theorem serial879 : serialCode code879 = [16, 290, 308, 560, 562] := Eq.refl [16, 290, 308, 560, 562]

private theorem decoded879 : decodeKey 4 [16, 290, 308, 560, 562] = some code879 := by
  rw [← serial879]
  exact decodeKey_serial code879 (by decide) (by decide +kernel)

private def code880 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 2, 4, 1, 1].get⟩

private def adj880 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3, 6], [5, 10, 11], [1, 5], [9, 10, 11], [2, 3], [1, 7], [6, 8], [7, 9], [4, 8], [2, 4], [2, 4]]

private def witness880 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 3), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (5, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 3), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 2), (1, 1), (4, 1), (5, 3), (4, 2), (3, 2), (1, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 2), (1, 1), (2, 1), (3, 1), (4, 1), (5, 3), (3, 1), (3, 1)], #v[(6, 3), (5, 3), (2, 2), (4, 2), (0, 1), (3, 2), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (0, 1), (3, 1), (4, 1), (5, 3), (4, 2), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (4, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 2), (5, 2)], #v[(3, 1), (2, 1), (5, 3), (3, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (4, 2), (4, 1), (2, 1), (5, 3), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 2), (5, 3), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (5, 2), (4, 1), (3, 1), (2, 1), (0, 1), (2, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (5, 2), (4, 1), (3, 1), (2, 1), (2, 2), (0, 1)]]

private def scaled880 : Vector Nat 12 := #v[0, 108, 91, 84, 75, 86, 64, 62, 64, 66, 28, 28]

private theorem bfs880 : bfsCheck 12 (adjData adj880) (witnessData witness880) = true := Eq.refl true

private theorem scores880 : scoresCheck 12 6 (witnessData witness880) scaled880.toList = true := Eq.refl true

private theorem margin880 : marginCheck 12 (adjData adj880) scaled880.toList = true := Eq.refl true

private def vertices880 : Vector code880.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code880.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code880.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code880.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code880.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code880.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code880.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code880.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code880.extra 4))⟩]

private def edges880 : List (code880.Vertex × code880.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code880.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code880.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code880.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code880.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code880.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code880.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code880.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code880.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code880.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code880.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code880.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code880.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code880.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code880.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code880.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code880.extra 4))⟩, Sum.inl 3)]

private theorem increasing880 : MostafaCompact.increasing (vertices880.toList.map (vertexKey code880)) = true := Eq.refl true

private theorem verticesChecked880 : (letI := codeOrder code880; vertexVector code880.Vertex) = vertices880 :=
  vertexVector_of_increasing code880 vertices880 increasing880

private theorem edgesChecked880 : ((orderedEdges code880) == edges880) = true := Eq.refl true

private theorem adjRaw880 : ((predecessorsFrom code880 vertices880 edges880).toList == adj880.toList) = true := Eq.refl true

private theorem adjChecked880 : (letI := codeOrder code880; indexedPredecessors code880.graph) = adj880 := by
  rw [← predecessorsFrom_eq, verticesChecked880, beq_iff_eq.mp edgesChecked880]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw880)

private theorem serial880 : serialCode code880 = [16, 290, 308, 561, 561] := Eq.refl [16, 290, 308, 561, 561]

private theorem decoded880 : decodeKey 4 [16, 290, 308, 561, 561] = some code880 := by
  rw [← serial880]
  exact decodeKey_serial code880 (by decide) (by decide +kernel)

private def code881 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 2, 5, 0, 1].get⟩

private def adj881 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3, 6], [4, 5, 11], [1, 5], [2, 10, 11], [2, 3], [1, 7], [6, 8], [7, 9], [8, 10], [4, 9], [2, 4]]

private def witness881 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (4, 1), (2, 1), (5, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1)], #v[(3, 1), (2, 1), (5, 2), (3, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1)], #v[(4, 1), (3, 1), (4, 1), (4, 1), (3, 1), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (5, 2), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1)], #v[(6, 2), (5, 2), (2, 1), (4, 1), (1, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (0, 1)]]

private def scaled881 : Vector Nat 12 := #v[0, 38, 29, 29, 25, 29, 23, 21, 21, 21, 22, 0]

private theorem bfs881 : bfsCheck 12 (adjData adj881) (witnessData witness881) = true := Eq.refl true

private theorem scores881 : scoresCheck 12 2 (witnessData witness881) scaled881.toList = true := Eq.refl true

private theorem margin881 : marginCheck 12 (adjData adj881) scaled881.toList = true := Eq.refl true

private def vertices881 : Vector code881.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code881.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code881.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code881.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code881.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code881.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code881.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code881.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code881.extra 4))⟩]

private def edges881 : List (code881.Vertex × code881.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code881.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code881.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code881.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code881.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code881.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code881.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code881.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code881.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code881.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code881.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code881.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code881.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code881.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code881.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code881.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code881.extra 4))⟩, Sum.inl 3)]

private theorem increasing881 : MostafaCompact.increasing (vertices881.toList.map (vertexKey code881)) = true := Eq.refl true

private theorem verticesChecked881 : (letI := codeOrder code881; vertexVector code881.Vertex) = vertices881 :=
  vertexVector_of_increasing code881 vertices881 increasing881

private theorem edgesChecked881 : ((orderedEdges code881) == edges881) = true := Eq.refl true

private theorem adjRaw881 : ((predecessorsFrom code881 vertices881 edges881).toList == adj881.toList) = true := Eq.refl true

private theorem adjChecked881 : (letI := codeOrder code881; indexedPredecessors code881.graph) = adj881 := by
  rw [← predecessorsFrom_eq, verticesChecked881, beq_iff_eq.mp edgesChecked881]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw881)

private theorem serial881 : serialCode code881 = [16, 290, 309, 560, 561] := Eq.refl [16, 290, 309, 560, 561]

private theorem decoded881 : decodeKey 4 [16, 290, 309, 560, 561] = some code881 := by
  rw [← serial881]
  exact decodeKey_serial code881 (by decide) (by decide +kernel)

private def code882 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 3, 3, 0, 2].get⟩

private def adj882 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3, 7], [4, 6, 10], [1, 5], [2, 9, 11], [3, 6], [2, 5], [1, 8], [7, 9], [4, 8], [2, 11], [4, 10]]

private def witness882 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (6, 1), (6, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (5, 1), (5, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 2)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 2)], #v[(5, 1), (4, 1), (1, 1), (4, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 2)], #v[(2, 1), (1, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 2), (3, 1), (2, 1), (5, 2), (4, 2), (3, 2), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 2), (5, 2), (1, 1), (4, 2), (3, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled882 : Vector Nat 12 := #v[0, 32, 32, 22, 32, 24, 26, 22, 24, 26, 4, 4]

private theorem bfs882 : bfsCheck 12 (adjData adj882) (witnessData witness882) = true := Eq.refl true

private theorem scores882 : scoresCheck 12 2 (witnessData witness882) scaled882.toList = true := Eq.refl true

private theorem margin882 : marginCheck 12 (adjData adj882) scaled882.toList = true := Eq.refl true

private def vertices882 : Vector code882.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code882.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code882.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code882.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code882.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code882.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code882.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code882.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code882.extra 4))⟩]

private def edges882 : List (code882.Vertex × code882.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code882.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code882.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code882.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code882.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code882.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code882.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code882.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code882.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code882.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code882.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code882.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code882.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code882.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code882.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code882.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code882.extra 4))⟩, Sum.inl 3)]

private theorem increasing882 : MostafaCompact.increasing (vertices882.toList.map (vertexKey code882)) = true := Eq.refl true

private theorem verticesChecked882 : (letI := codeOrder code882; vertexVector code882.Vertex) = vertices882 :=
  vertexVector_of_increasing code882 vertices882 increasing882

private theorem edgesChecked882 : ((orderedEdges code882) == edges882) = true := Eq.refl true

private theorem adjRaw882 : ((predecessorsFrom code882 vertices882 edges882).toList == adj882.toList) = true := Eq.refl true

private theorem adjChecked882 : (letI := codeOrder code882; indexedPredecessors code882.graph) = adj882 := by
  rw [← predecessorsFrom_eq, verticesChecked882, beq_iff_eq.mp edgesChecked882]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw882)

private theorem serial882 : serialCode code882 = [16, 291, 307, 560, 562] := Eq.refl [16, 291, 307, 560, 562]

private theorem decoded882 : decodeKey 4 [16, 291, 307, 560, 562] = some code882 := by
  rw [← serial882]
  exact decodeKey_serial code882 (by decide) (by decide +kernel)

private def code883 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 3, 3, 1, 1].get⟩

private def adj883 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3, 7], [6, 10, 11], [1, 5], [9, 10, 11], [3, 6], [2, 5], [1, 8], [7, 9], [4, 8], [2, 4], [2, 4]]

private def witness883 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (6, 2), (6, 2)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (5, 2), (5, 2)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (2, 2), (2, 1), (1, 1), (5, 3), (4, 2), (3, 2), (1, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (5, 3), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 2), (5, 3), (0, 1), (4, 2), (3, 2), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (4, 2), (0, 1), (1, 1), (3, 1), (4, 1), (5, 3), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 2), (1, 1), (0, 1), (4, 1), (5, 3), (4, 2), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (5, 3), (2, 1), (3, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (4, 1), (4, 1)], #v[(3, 1), (2, 1), (4, 2), (3, 1), (2, 1), (4, 1), (5, 3), (1, 1), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (3, 2), (4, 1), (1, 1), (5, 3), (4, 2), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(6, 2), (5, 2), (1, 1), (4, 1), (1, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (0, 1), (2, 2)], #v[(6, 2), (5, 2), (1, 1), (4, 1), (1, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (2, 2), (0, 1)]]

private def scaled883 : Vector Nat 12 := #v[0, 104, 81, 72, 81, 74, 76, 72, 74, 76, 26, 26]

private theorem bfs883 : bfsCheck 12 (adjData adj883) (witnessData witness883) = true := Eq.refl true

private theorem scores883 : scoresCheck 12 6 (witnessData witness883) scaled883.toList = true := Eq.refl true

private theorem margin883 : marginCheck 12 (adjData adj883) scaled883.toList = true := Eq.refl true

private def vertices883 : Vector code883.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code883.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code883.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code883.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code883.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code883.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code883.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code883.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code883.extra 4))⟩]

private def edges883 : List (code883.Vertex × code883.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code883.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code883.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code883.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code883.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code883.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code883.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code883.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code883.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code883.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code883.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code883.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code883.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code883.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code883.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code883.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code883.extra 4))⟩, Sum.inl 3)]

private theorem increasing883 : MostafaCompact.increasing (vertices883.toList.map (vertexKey code883)) = true := Eq.refl true

private theorem verticesChecked883 : (letI := codeOrder code883; vertexVector code883.Vertex) = vertices883 :=
  vertexVector_of_increasing code883 vertices883 increasing883

private theorem edgesChecked883 : ((orderedEdges code883) == edges883) = true := Eq.refl true

private theorem adjRaw883 : ((predecessorsFrom code883 vertices883 edges883).toList == adj883.toList) = true := Eq.refl true

private theorem adjChecked883 : (letI := codeOrder code883; indexedPredecessors code883.graph) = adj883 := by
  rw [← predecessorsFrom_eq, verticesChecked883, beq_iff_eq.mp edgesChecked883]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw883)

private theorem serial883 : serialCode code883 = [16, 291, 307, 561, 561] := Eq.refl [16, 291, 307, 561, 561]

private theorem decoded883 : decodeKey 4 [16, 291, 307, 561, 561] = some code883 := by
  rw [← serial883]
  exact decodeKey_serial code883 (by decide) (by decide +kernel)

private def code884 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 3, 4, 0, 1].get⟩

private def adj884 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3, 7], [4, 6, 11], [1, 5], [2, 10, 11], [3, 6], [2, 5], [1, 8], [7, 9], [8, 10], [4, 9], [2, 4]]

private def witness884 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 2), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 2), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 2), (5, 2), (1, 1), (4, 1), (0, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (5, 2), (2, 1), (4, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (3, 1), (4, 1), (5, 2), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1)], #v[(4, 1), (3, 1), (3, 1), (4, 1), (2, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (5, 2), (1, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (3, 1), (2, 1), (0, 1)]]

private def scaled884 : Vector Nat 12 := #v[0, 36, 27, 27, 24, 27, 27, 23, 23, 23, 23, 0]

private theorem bfs884 : bfsCheck 12 (adjData adj884) (witnessData witness884) = true := Eq.refl true

private theorem scores884 : scoresCheck 12 2 (witnessData witness884) scaled884.toList = true := Eq.refl true

private theorem margin884 : marginCheck 12 (adjData adj884) scaled884.toList = true := Eq.refl true

private def vertices884 : Vector code884.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code884.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code884.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code884.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code884.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code884.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code884.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code884.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code884.extra 4))⟩]

private def edges884 : List (code884.Vertex × code884.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code884.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code884.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code884.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code884.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code884.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code884.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code884.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code884.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code884.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code884.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code884.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code884.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code884.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code884.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code884.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code884.extra 4))⟩, Sum.inl 3)]

private theorem increasing884 : MostafaCompact.increasing (vertices884.toList.map (vertexKey code884)) = true := Eq.refl true

private theorem verticesChecked884 : (letI := codeOrder code884; vertexVector code884.Vertex) = vertices884 :=
  vertexVector_of_increasing code884 vertices884 increasing884

private theorem edgesChecked884 : ((orderedEdges code884) == edges884) = true := Eq.refl true

private theorem adjRaw884 : ((predecessorsFrom code884 vertices884 edges884).toList == adj884.toList) = true := Eq.refl true

private theorem adjChecked884 : (letI := codeOrder code884; indexedPredecessors code884.graph) = adj884 := by
  rw [← predecessorsFrom_eq, verticesChecked884, beq_iff_eq.mp edgesChecked884]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw884)

private theorem serial884 : serialCode code884 = [16, 291, 308, 560, 561] := Eq.refl [16, 291, 308, 560, 561]

private theorem decoded884 : decodeKey 4 [16, 291, 308, 560, 561] = some code884 := by
  rw [← serial884]
  exact decodeKey_serial code884 (by decide) (by decide +kernel)

private def code885 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 0, 0, 7].get⟩

private def adj885 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 3, 4], [2, 4, 5], [2, 3, 11], [3, 6], [5, 7], [6, 8], [7, 9], [8, 10], [9, 11], [4, 10]]

private def witness885 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(7, 2), (6, 2), (5, 2), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (4, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled885 : Vector Nat 12 := #v[0, 20, 36, 33, 33, 27, 21, 15, 12, 15, 21, 27]

private theorem bfs885 : bfsCheck 12 (adjData adj885) (witnessData witness885) = true := Eq.refl true

private theorem scores885 : scoresCheck 12 2 (witnessData witness885) scaled885.toList = true := Eq.refl true

private theorem margin885 : marginCheck 12 (adjData adj885) scaled885.toList = true := Eq.refl true

private def vertices885 : Vector code885.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code885.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code885.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code885.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code885.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code885.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code885.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code885.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code885.extra 4))⟩]

private def edges885 : List (code885.Vertex × code885.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code885.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code885.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code885.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code885.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code885.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code885.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code885.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code885.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code885.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code885.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code885.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code885.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code885.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code885.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code885.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code885.extra 4))⟩, Sum.inl 3)]

private theorem increasing885 : MostafaCompact.increasing (vertices885.toList.map (vertexKey code885)) = true := Eq.refl true

private theorem verticesChecked885 : (letI := codeOrder code885; vertexVector code885.Vertex) = vertices885 :=
  vertexVector_of_increasing code885 vertices885 increasing885

private theorem edgesChecked885 : ((orderedEdges code885) == edges885) = true := Eq.refl true

private theorem adjRaw885 : ((predecessorsFrom code885 vertices885 edges885).toList == adj885.toList) = true := Eq.refl true

private theorem adjChecked885 : (letI := codeOrder code885; indexedPredecessors code885.graph) = adj885 := by
  rw [← predecessorsFrom_eq, verticesChecked885, beq_iff_eq.mp edgesChecked885]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw885)

private theorem serial885 : serialCode code885 = [17, 288, 304, 560, 567] := Eq.refl [17, 288, 304, 560, 567]

private theorem decoded885 : decodeKey 4 [17, 288, 304, 560, 567] = some code885 := by
  rw [← serial885]
  exact decodeKey_serial code885 (by decide) (by decide +kernel)

private def code886 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 0, 1, 6].get⟩

private def adj886 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 3, 4], [2, 5, 6], [2, 5, 11], [3, 4], [3, 7], [6, 8], [7, 9], [8, 10], [9, 11], [4, 10]]

private def witness886 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 2), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 2), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 2), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 2), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 2), (3, 2)], #v[(3, 1), (2, 1), (1, 1), (2, 2), (0, 1), (1, 1), (3, 2), (4, 2), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 2), (3, 2), (2, 2), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 2)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (4, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 2), (2, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 2), (1, 1), (2, 1), (4, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled886 : Vector Nat 12 := #v[0, 20, 42, 33, 33, 6, 24, 18, 12, 12, 18, 24]

private theorem bfs886 : bfsCheck 12 (adjData adj886) (witnessData witness886) = true := Eq.refl true

private theorem scores886 : scoresCheck 12 2 (witnessData witness886) scaled886.toList = true := Eq.refl true

private theorem margin886 : marginCheck 12 (adjData adj886) scaled886.toList = true := Eq.refl true

private def vertices886 : Vector code886.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code886.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code886.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code886.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code886.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code886.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code886.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code886.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code886.extra 4))⟩]

private def edges886 : List (code886.Vertex × code886.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code886.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code886.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code886.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code886.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code886.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code886.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code886.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code886.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code886.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code886.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code886.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code886.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code886.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code886.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code886.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code886.extra 4))⟩, Sum.inl 3)]

private theorem increasing886 : MostafaCompact.increasing (vertices886.toList.map (vertexKey code886)) = true := Eq.refl true

private theorem verticesChecked886 : (letI := codeOrder code886; vertexVector code886.Vertex) = vertices886 :=
  vertexVector_of_increasing code886 vertices886 increasing886

private theorem edgesChecked886 : ((orderedEdges code886) == edges886) = true := Eq.refl true

private theorem adjRaw886 : ((predecessorsFrom code886 vertices886 edges886).toList == adj886.toList) = true := Eq.refl true

private theorem adjChecked886 : (letI := codeOrder code886; indexedPredecessors code886.graph) = adj886 := by
  rw [← predecessorsFrom_eq, verticesChecked886, beq_iff_eq.mp edgesChecked886]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw886)

private theorem serial886 : serialCode code886 = [17, 288, 304, 561, 566] := Eq.refl [17, 288, 304, 561, 566]

private theorem decoded886 : decodeKey 4 [17, 288, 304, 561, 566] = some code886 := by
  rw [← serial886]
  exact decodeKey_serial code886 (by decide) (by decide +kernel)

private def code887 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 0, 2, 5].get⟩

private def adj887 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 3, 4], [2, 5, 7], [2, 6, 11], [3, 6], [4, 5], [3, 8], [7, 9], [8, 10], [9, 11], [4, 10]]

private def witness887 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 2), (5, 2), (4, 2), (3, 1), (3, 1), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 2), (2, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled887 : Vector Nat 12 := #v[0, 20, 45, 35, 35, 6, 6, 21, 13, 9, 13, 21]

private theorem bfs887 : bfsCheck 12 (adjData adj887) (witnessData witness887) = true := Eq.refl true

private theorem scores887 : scoresCheck 12 2 (witnessData witness887) scaled887.toList = true := Eq.refl true

private theorem margin887 : marginCheck 12 (adjData adj887) scaled887.toList = true := Eq.refl true

private def vertices887 : Vector code887.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code887.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code887.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code887.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code887.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code887.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code887.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code887.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code887.extra 4))⟩]

private def edges887 : List (code887.Vertex × code887.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code887.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code887.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code887.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code887.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code887.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code887.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code887.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code887.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code887.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code887.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code887.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code887.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code887.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code887.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code887.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code887.extra 4))⟩, Sum.inl 3)]

private theorem increasing887 : MostafaCompact.increasing (vertices887.toList.map (vertexKey code887)) = true := Eq.refl true

private theorem verticesChecked887 : (letI := codeOrder code887; vertexVector code887.Vertex) = vertices887 :=
  vertexVector_of_increasing code887 vertices887 increasing887

private theorem edgesChecked887 : ((orderedEdges code887) == edges887) = true := Eq.refl true

private theorem adjRaw887 : ((predecessorsFrom code887 vertices887 edges887).toList == adj887.toList) = true := Eq.refl true

private theorem adjChecked887 : (letI := codeOrder code887; indexedPredecessors code887.graph) = adj887 := by
  rw [← predecessorsFrom_eq, verticesChecked887, beq_iff_eq.mp edgesChecked887]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw887)

private theorem serial887 : serialCode code887 = [17, 288, 304, 562, 565] := Eq.refl [17, 288, 304, 562, 565]

private theorem decoded887 : decodeKey 4 [17, 288, 304, 562, 565] = some code887 := by
  rw [← serial887]
  exact decodeKey_serial code887 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 876).take 12 = [[16, 290, 306, 562, 562], [16, 290, 307, 560, 563], [16, 290, 307, 561, 562], [16, 290, 308, 560, 562], [16, 290, 308, 561, 561], [16, 290, 309, 560, 561], [16, 291, 307, 560, 562], [16, 291, 307, 561, 561], [16, 291, 308, 560, 561], [17, 288, 304, 560, 567], [17, 288, 304, 561, 566], [17, 288, 304, 562, 565]] :=
  Eq.refl [[16, 290, 306, 562, 562], [16, 290, 307, 560, 563], [16, 290, 307, 561, 562], [16, 290, 308, 560, 562], [16, 290, 308, 561, 561], [16, 290, 309, 560, 561], [16, 291, 307, 560, 562], [16, 291, 307, 561, 561], [16, 291, 308, 560, 561], [17, 288, 304, 560, 567], [17, 288, 304, 561, 566], [17, 288, 304, 562, 565]]

theorem slice876 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 876 12 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded876 (MostafaFinal.strict_of_compact code876 adj876 witness876
    scaled876 2 adjChecked876.symm bfs876 scores876 margin876)
  (scoresOn_cons decoded877 (MostafaFinal.strict_of_compact code877 adj877 witness877
    scaled877 2 adjChecked877.symm bfs877 scores877 margin877)
  (scoresOn_cons decoded878 (MostafaFinal.strict_of_compact code878 adj878 witness878
    scaled878 2 adjChecked878.symm bfs878 scores878 margin878)
  (scoresOn_cons decoded879 (MostafaFinal.strict_of_compact code879 adj879 witness879
    scaled879 2 adjChecked879.symm bfs879 scores879 margin879)
  (scoresOn_cons decoded880 (MostafaFinal.strict_of_compact code880 adj880 witness880
    scaled880 6 adjChecked880.symm bfs880 scores880 margin880)
  (scoresOn_cons decoded881 (MostafaFinal.strict_of_compact code881 adj881 witness881
    scaled881 2 adjChecked881.symm bfs881 scores881 margin881)
  (scoresOn_cons decoded882 (MostafaFinal.strict_of_compact code882 adj882 witness882
    scaled882 2 adjChecked882.symm bfs882 scores882 margin882)
  (scoresOn_cons decoded883 (MostafaFinal.strict_of_compact code883 adj883 witness883
    scaled883 6 adjChecked883.symm bfs883 scores883 margin883)
  (scoresOn_cons decoded884 (MostafaFinal.strict_of_compact code884 adj884 witness884
    scaled884 2 adjChecked884.symm bfs884 scores884 margin884)
  (scoresOn_cons decoded885 (MostafaFinal.strict_of_compact code885 adj885 witness885
    scaled885 2 adjChecked885.symm bfs885 scores885 margin885)
  (scoresOn_cons decoded886 (MostafaFinal.strict_of_compact code886 adj886 witness886
    scaled886 2 adjChecked886.symm bfs886 scores886 margin886)
  (scoresOn_cons decoded887 (MostafaFinal.strict_of_compact code887 adj887 witness887
    scaled887 2 adjChecked887.symm bfs887 scores887 margin887)
  (scoresOn_nil 4)))))))))))))

end Orbit4At876N12Extra
