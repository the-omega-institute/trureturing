/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From0600/Orbit4At708N12Extra
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 708 through 719. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At708N12Extra

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code708 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 1, 0, 3].get⟩

private def adj708 : Vector (List (Fin 10)) 10 := #v[[1], [0, 2], [1, 4, 6], [4, 5, 7], [2, 3], [3, 6, 9], [2, 5], [3, 8], [7, 9], [5, 8]]

private def witness708 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (4, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled708 : Vector Nat 10 := #v[0, 16, 30, 21, 15, 21, 15, 7, 2, 7]

private theorem bfs708 : bfsCheck 10 (adjData adj708) (witnessData witness708) = true := Eq.refl true

private theorem scores708 : scoresCheck 10 2 (witnessData witness708) scaled708.toList = true := Eq.refl true

private theorem margin708 : marginCheck 10 (adjData adj708) scaled708.toList = true := Eq.refl true

private def vertices708 : Vector code708.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code708.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code708.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code708.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code708.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code708.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code708.extra 4))⟩]

private def edges708 : List (code708.Vertex × code708.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code708.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code708.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code708.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code708.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code708.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code708.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code708.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code708.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code708.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code708.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code708.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code708.extra 4))⟩, Sum.inl 3)]

private theorem increasing708 : MostafaCompact.increasing (vertices708.toList.map (vertexKey code708)) = true := Eq.refl true

private theorem verticesChecked708 : (letI := codeOrder code708; vertexVector code708.Vertex) = vertices708 :=
  vertexVector_of_increasing code708 vertices708 increasing708

private theorem edgesChecked708 : ((orderedEdges code708) == edges708) = true := Eq.refl true

private theorem adjRaw708 : ((predecessorsFrom code708 vertices708 edges708).toList == adj708.toList) = true := Eq.refl true

private theorem adjChecked708 : (letI := codeOrder code708; indexedPredecessors code708.graph) = adj708 := by
  rw [← predecessorsFrom_eq, verticesChecked708, beq_iff_eq.mp edgesChecked708]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw708)

private theorem serial708 : serialCode code708 = [17, 289, 305, 560, 563] := Eq.refl [17, 289, 305, 560, 563]

private theorem decoded708 : decodeKey 4 [17, 289, 305, 560, 563] = some code708 := by
  rw [← serial708]
  exact decodeKey_serial code708 (by decide) (by decide +kernel)

private def code709 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 1, 1, 2].get⟩

private def adj709 : Vector (List (Fin 10)) 10 := #v[[1], [0, 2], [1, 4, 6], [4, 7, 8], [2, 3], [6, 7, 9], [2, 5], [3, 5], [3, 9], [5, 8]]

private def witness709 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (4, 1), (3, 1), (5, 2), (5, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 2), (4, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 2), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (1, 1), (1, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (2, 1), (2, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 2), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled709 : Vector Nat 10 := #v[0, 16, 32, 18, 16, 18, 16, 4, 4, 4]

private theorem bfs709 : bfsCheck 10 (adjData adj709) (witnessData witness709) = true := Eq.refl true

private theorem scores709 : scoresCheck 10 2 (witnessData witness709) scaled709.toList = true := Eq.refl true

private theorem margin709 : marginCheck 10 (adjData adj709) scaled709.toList = true := Eq.refl true

private def vertices709 : Vector code709.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code709.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code709.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code709.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code709.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code709.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code709.extra 4))⟩]

private def edges709 : List (code709.Vertex × code709.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code709.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code709.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code709.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code709.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code709.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code709.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code709.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code709.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code709.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code709.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code709.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code709.extra 4))⟩, Sum.inl 3)]

private theorem increasing709 : MostafaCompact.increasing (vertices709.toList.map (vertexKey code709)) = true := Eq.refl true

private theorem verticesChecked709 : (letI := codeOrder code709; vertexVector code709.Vertex) = vertices709 :=
  vertexVector_of_increasing code709 vertices709 increasing709

private theorem edgesChecked709 : ((orderedEdges code709) == edges709) = true := Eq.refl true

private theorem adjRaw709 : ((predecessorsFrom code709 vertices709 edges709).toList == adj709.toList) = true := Eq.refl true

private theorem adjChecked709 : (letI := codeOrder code709; indexedPredecessors code709.graph) = adj709 := by
  rw [← predecessorsFrom_eq, verticesChecked709, beq_iff_eq.mp edgesChecked709]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw709)

private theorem serial709 : serialCode code709 = [17, 289, 305, 561, 562] := Eq.refl [17, 289, 305, 561, 562]

private theorem decoded709 : decodeKey 4 [17, 289, 305, 561, 562] = some code709 := by
  rw [← serial709]
  exact decodeKey_serial code709 (by decide) (by decide +kernel)

private def code710 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 2, 0, 2].get⟩

private def adj710 : Vector (List (Fin 10)) 10 := #v[[1], [0, 2], [1, 4, 6], [4, 5, 8], [2, 3], [3, 7, 9], [2, 7], [5, 6], [3, 9], [5, 8]]

private def witness710 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (5, 2), (3, 1), (4, 1), (5, 1), (6, 3)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (4, 2), (2, 1), (3, 1), (4, 1), (5, 3)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (3, 2), (1, 1), (2, 1), (3, 1), (4, 3)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1), (2, 2)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (2, 1), (3, 2)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (2, 1), (0, 1), (1, 1), (4, 3), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 2), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 2), (4, 3), (3, 2), (0, 1), (1, 1)], #v[(6, 3), (5, 3), (4, 3), (2, 2), (3, 2), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled710 : Vector Nat 10 := #v[0, 48, 98, 70, 62, 52, 36, 34, 12, 8]

private theorem bfs710 : bfsCheck 10 (adjData adj710) (witnessData witness710) = true := Eq.refl true

private theorem scores710 : scoresCheck 10 6 (witnessData witness710) scaled710.toList = true := Eq.refl true

private theorem margin710 : marginCheck 10 (adjData adj710) scaled710.toList = true := Eq.refl true

private def vertices710 : Vector code710.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code710.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code710.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code710.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code710.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code710.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code710.extra 4))⟩]

private def edges710 : List (code710.Vertex × code710.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code710.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code710.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code710.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code710.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code710.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code710.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code710.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code710.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code710.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code710.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code710.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code710.extra 4))⟩, Sum.inl 3)]

private theorem increasing710 : MostafaCompact.increasing (vertices710.toList.map (vertexKey code710)) = true := Eq.refl true

private theorem verticesChecked710 : (letI := codeOrder code710; vertexVector code710.Vertex) = vertices710 :=
  vertexVector_of_increasing code710 vertices710 increasing710

private theorem edgesChecked710 : ((orderedEdges code710) == edges710) = true := Eq.refl true

private theorem adjRaw710 : ((predecessorsFrom code710 vertices710 edges710).toList == adj710.toList) = true := Eq.refl true

private theorem adjChecked710 : (letI := codeOrder code710; indexedPredecessors code710.graph) = adj710 := by
  rw [← predecessorsFrom_eq, verticesChecked710, beq_iff_eq.mp edgesChecked710]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw710)

private theorem serial710 : serialCode code710 = [17, 289, 306, 560, 562] := Eq.refl [17, 289, 306, 560, 562]

private theorem decoded710 : decodeKey 4 [17, 289, 306, 560, 562] = some code710 := by
  rw [← serial710]
  exact decodeKey_serial code710 (by decide) (by decide +kernel)

private def code711 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 2, 1, 1].get⟩

private def adj711 : Vector (List (Fin 10)) 10 := #v[[1], [0, 2], [1, 4, 6], [4, 8, 9], [2, 3], [7, 8, 9], [2, 7], [5, 6], [3, 5], [3, 5]]

private def witness711 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2), (3, 1), (3, 2), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (3, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 2), (3, 2), (0, 1), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 2), (3, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 2)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (2, 2), (0, 1)]]

private def scaled711 : Vector Nat 10 := #v[0, 16, 34, 19, 20, 11, 14, 12, 3, 3]

private theorem bfs711 : bfsCheck 10 (adjData adj711) (witnessData witness711) = true := Eq.refl true

private theorem scores711 : scoresCheck 10 2 (witnessData witness711) scaled711.toList = true := Eq.refl true

private theorem margin711 : marginCheck 10 (adjData adj711) scaled711.toList = true := Eq.refl true

private def vertices711 : Vector code711.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code711.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code711.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code711.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code711.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code711.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code711.extra 4))⟩]

private def edges711 : List (code711.Vertex × code711.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code711.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code711.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code711.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code711.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code711.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code711.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code711.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code711.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code711.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code711.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code711.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code711.extra 4))⟩, Sum.inl 3)]

private theorem increasing711 : MostafaCompact.increasing (vertices711.toList.map (vertexKey code711)) = true := Eq.refl true

private theorem verticesChecked711 : (letI := codeOrder code711; vertexVector code711.Vertex) = vertices711 :=
  vertexVector_of_increasing code711 vertices711 increasing711

private theorem edgesChecked711 : ((orderedEdges code711) == edges711) = true := Eq.refl true

private theorem adjRaw711 : ((predecessorsFrom code711 vertices711 edges711).toList == adj711.toList) = true := Eq.refl true

private theorem adjChecked711 : (letI := codeOrder code711; indexedPredecessors code711.graph) = adj711 := by
  rw [← predecessorsFrom_eq, verticesChecked711, beq_iff_eq.mp edgesChecked711]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw711)

private theorem serial711 : serialCode code711 = [17, 289, 306, 561, 561] := Eq.refl [17, 289, 306, 561, 561]

private theorem decoded711 : decodeKey 4 [17, 289, 306, 561, 561] = some code711 := by
  rw [← serial711]
  exact decodeKey_serial code711 (by decide) (by decide +kernel)

private def code712 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 3, 0, 1].get⟩

private def adj712 : Vector (List (Fin 10)) 10 := #v[[1], [0, 2], [1, 4, 6], [4, 5, 9], [2, 3], [3, 8, 9], [2, 7], [6, 8], [5, 7], [3, 5]]

private def witness712 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 2)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (0, 1)]]

private def scaled712 : Vector Nat 10 := #v[0, 16, 35, 19, 21, 11, 14, 11, 9, 0]

private theorem bfs712 : bfsCheck 10 (adjData adj712) (witnessData witness712) = true := Eq.refl true

private theorem scores712 : scoresCheck 10 2 (witnessData witness712) scaled712.toList = true := Eq.refl true

private theorem margin712 : marginCheck 10 (adjData adj712) scaled712.toList = true := Eq.refl true

private def vertices712 : Vector code712.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code712.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code712.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code712.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code712.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code712.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code712.extra 4))⟩]

private def edges712 : List (code712.Vertex × code712.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code712.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code712.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code712.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code712.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code712.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code712.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code712.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code712.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code712.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code712.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code712.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code712.extra 4))⟩, Sum.inl 3)]

private theorem increasing712 : MostafaCompact.increasing (vertices712.toList.map (vertexKey code712)) = true := Eq.refl true

private theorem verticesChecked712 : (letI := codeOrder code712; vertexVector code712.Vertex) = vertices712 :=
  vertexVector_of_increasing code712 vertices712 increasing712

private theorem edgesChecked712 : ((orderedEdges code712) == edges712) = true := Eq.refl true

private theorem adjRaw712 : ((predecessorsFrom code712 vertices712 edges712).toList == adj712.toList) = true := Eq.refl true

private theorem adjChecked712 : (letI := codeOrder code712; indexedPredecessors code712.graph) = adj712 := by
  rw [← predecessorsFrom_eq, verticesChecked712, beq_iff_eq.mp edgesChecked712]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw712)

private theorem serial712 : serialCode code712 = [17, 289, 307, 560, 561] := Eq.refl [17, 289, 307, 560, 561]

private theorem decoded712 : decodeKey 4 [17, 289, 307, 560, 561] = some code712 := by
  rw [← serial712]
  exact decodeKey_serial code712 (by decide) (by decide +kernel)

private def code713 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 2, 2, 0, 1].get⟩

private def adj713 : Vector (List (Fin 10)) 10 := #v[[1], [0, 2], [1, 4, 7], [5, 6, 9], [2, 6], [3, 8, 9], [3, 4], [2, 8], [5, 7], [3, 5]]

private def witness713 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (3, 1), (5, 1), (4, 1), (3, 1), (4, 1), (6, 2)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 1), (5, 2)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (4, 2)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1)], #v[(6, 2), (5, 2), (4, 2), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (0, 1)]]

private def scaled713 : Vector Nat 10 := #v[0, 16, 34, 13, 17, 13, 15, 17, 15, 0]

private theorem bfs713 : bfsCheck 10 (adjData adj713) (witnessData witness713) = true := Eq.refl true

private theorem scores713 : scoresCheck 10 2 (witnessData witness713) scaled713.toList = true := Eq.refl true

private theorem margin713 : marginCheck 10 (adjData adj713) scaled713.toList = true := Eq.refl true

private def vertices713 : Vector code713.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code713.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code713.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code713.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code713.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code713.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code713.extra 4))⟩]

private def edges713 : List (code713.Vertex × code713.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code713.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code713.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code713.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code713.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code713.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code713.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code713.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code713.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code713.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code713.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code713.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code713.extra 4))⟩, Sum.inl 3)]

private theorem increasing713 : MostafaCompact.increasing (vertices713.toList.map (vertexKey code713)) = true := Eq.refl true

private theorem verticesChecked713 : (letI := codeOrder code713; vertexVector code713.Vertex) = vertices713 :=
  vertexVector_of_increasing code713 vertices713 increasing713

private theorem edgesChecked713 : ((orderedEdges code713) == edges713) = true := Eq.refl true

private theorem adjRaw713 : ((predecessorsFrom code713 vertices713 edges713).toList == adj713.toList) = true := Eq.refl true

private theorem adjChecked713 : (letI := codeOrder code713; indexedPredecessors code713.graph) = adj713 := by
  rw [← predecessorsFrom_eq, verticesChecked713, beq_iff_eq.mp edgesChecked713]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw713)

private theorem serial713 : serialCode code713 = [17, 290, 306, 560, 561] := Eq.refl [17, 290, 306, 560, 561]

private theorem decoded713 : decodeKey 4 [17, 290, 306, 560, 561] = some code713 := by
  rw [← serial713]
  exact decodeKey_serial code713 (by decide) (by decide +kernel)

private def code714 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 0, 0, 4].get⟩

private def adj714 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [3, 4, 5], [1, 2], [2, 5, 6], [2, 4, 9], [4, 7], [6, 8], [7, 9], [5, 8]]

private def witness714 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 2), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled714 : Vector Nat 10 := #v[0, 16, 36, 28, 20, 20, 12, 4, 4, 12]

private theorem bfs714 : bfsCheck 10 (adjData adj714) (witnessData witness714) = true := Eq.refl true

private theorem scores714 : scoresCheck 10 2 (witnessData witness714) scaled714.toList = true := Eq.refl true

private theorem margin714 : marginCheck 10 (adjData adj714) scaled714.toList = true := Eq.refl true

private def vertices714 : Vector code714.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code714.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code714.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code714.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code714.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code714.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code714.extra 4))⟩]

private def edges714 : List (code714.Vertex × code714.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code714.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code714.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code714.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code714.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code714.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code714.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code714.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code714.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code714.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code714.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code714.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code714.extra 4))⟩, Sum.inl 3)]

private theorem increasing714 : MostafaCompact.increasing (vertices714.toList.map (vertexKey code714)) = true := Eq.refl true

private theorem verticesChecked714 : (letI := codeOrder code714; vertexVector code714.Vertex) = vertices714 :=
  vertexVector_of_increasing code714 vertices714 increasing714

private theorem edgesChecked714 : ((orderedEdges code714) == edges714) = true := Eq.refl true

private theorem adjRaw714 : ((predecessorsFrom code714 vertices714 edges714).toList == adj714.toList) = true := Eq.refl true

private theorem adjChecked714 : (letI := codeOrder code714; indexedPredecessors code714.graph) = adj714 := by
  rw [← predecessorsFrom_eq, verticesChecked714, beq_iff_eq.mp edgesChecked714]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw714)

private theorem serial714 : serialCode code714 = [18, 288, 304, 560, 564] := Eq.refl [18, 288, 304, 560, 564]

private theorem decoded714 : decodeKey 4 [18, 288, 304, 560, 564] = some code714 := by
  rw [← serial714]
  exact decodeKey_serial code714 (by decide) (by decide +kernel)

private def code715 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 0, 1, 3].get⟩

private def adj715 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [3, 4, 5], [1, 2], [2, 6, 7], [2, 6, 9], [4, 5], [4, 8], [7, 9], [5, 8]]

private def witness715 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (4, 1), (5, 2), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 2), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 2), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 2), (1, 1), (1, 1), (2, 1), (3, 3)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 2), (0, 1), (1, 1), (3, 3), (2, 1), (1, 1)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (1, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 3), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 1), (2, 1), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 3), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled715 : Vector Nat 10 := #v[0, 48, 115, 84, 61, 61, 7, 23, 10, 23]

private theorem bfs715 : bfsCheck 10 (adjData adj715) (witnessData witness715) = true := Eq.refl true

private theorem scores715 : scoresCheck 10 6 (witnessData witness715) scaled715.toList = true := Eq.refl true

private theorem margin715 : marginCheck 10 (adjData adj715) scaled715.toList = true := Eq.refl true

private def vertices715 : Vector code715.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code715.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code715.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code715.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code715.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code715.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code715.extra 4))⟩]

private def edges715 : List (code715.Vertex × code715.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code715.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code715.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code715.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code715.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code715.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code715.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code715.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code715.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code715.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code715.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code715.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code715.extra 4))⟩, Sum.inl 3)]

private theorem increasing715 : MostafaCompact.increasing (vertices715.toList.map (vertexKey code715)) = true := Eq.refl true

private theorem verticesChecked715 : (letI := codeOrder code715; vertexVector code715.Vertex) = vertices715 :=
  vertexVector_of_increasing code715 vertices715 increasing715

private theorem edgesChecked715 : ((orderedEdges code715) == edges715) = true := Eq.refl true

private theorem adjRaw715 : ((predecessorsFrom code715 vertices715 edges715).toList == adj715.toList) = true := Eq.refl true

private theorem adjChecked715 : (letI := codeOrder code715; indexedPredecessors code715.graph) = adj715 := by
  rw [← predecessorsFrom_eq, verticesChecked715, beq_iff_eq.mp edgesChecked715]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw715)

private theorem serial715 : serialCode code715 = [18, 288, 304, 561, 563] := Eq.refl [18, 288, 304, 561, 563]

private theorem decoded715 : decodeKey 4 [18, 288, 304, 561, 563] = some code715 := by
  rw [← serial715]
  exact decodeKey_serial code715 (by decide) (by decide +kernel)

private def code716 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 0, 2, 2].get⟩

private def adj716 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [3, 4, 5], [1, 2], [2, 6, 8], [2, 7, 9], [4, 7], [5, 6], [4, 9], [5, 8]]

private def witness716 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (4, 1), (5, 1), (5, 1), (5, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (4, 1), (4, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (2, 1), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled716 : Vector Nat 10 := #v[0, 16, 38, 28, 20, 20, 3, 3, 3, 3]

private theorem bfs716 : bfsCheck 10 (adjData adj716) (witnessData witness716) = true := Eq.refl true

private theorem scores716 : scoresCheck 10 2 (witnessData witness716) scaled716.toList = true := Eq.refl true

private theorem margin716 : marginCheck 10 (adjData adj716) scaled716.toList = true := Eq.refl true

private def vertices716 : Vector code716.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code716.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code716.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code716.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code716.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code716.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code716.extra 4))⟩]

private def edges716 : List (code716.Vertex × code716.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code716.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code716.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code716.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code716.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code716.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code716.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code716.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code716.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code716.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code716.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code716.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code716.extra 4))⟩, Sum.inl 3)]

private theorem increasing716 : MostafaCompact.increasing (vertices716.toList.map (vertexKey code716)) = true := Eq.refl true

private theorem verticesChecked716 : (letI := codeOrder code716; vertexVector code716.Vertex) = vertices716 :=
  vertexVector_of_increasing code716 vertices716 increasing716

private theorem edgesChecked716 : ((orderedEdges code716) == edges716) = true := Eq.refl true

private theorem adjRaw716 : ((predecessorsFrom code716 vertices716 edges716).toList == adj716.toList) = true := Eq.refl true

private theorem adjChecked716 : (letI := codeOrder code716; indexedPredecessors code716.graph) = adj716 := by
  rw [← predecessorsFrom_eq, verticesChecked716, beq_iff_eq.mp edgesChecked716]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw716)

private theorem serial716 : serialCode code716 = [18, 288, 304, 562, 562] := Eq.refl [18, 288, 304, 562, 562]

private theorem decoded716 : decodeKey 4 [18, 288, 304, 562, 562] = some code716 := by
  rw [← serial716]
  exact decodeKey_serial code716 (by decide) (by decide +kernel)

private def code717 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 1, 0, 3].get⟩

private def adj717 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 5, 7], [4, 6, 9], [2, 5], [4, 8], [7, 9], [5, 8]]

private def witness717 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 1), (6, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (5, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (3, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (4, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 1), (2, 1)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 2), (1, 1), (0, 1), (3, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled717 : Vector Nat 10 := #v[0, 16, 38, 28, 28, 16, 8, 10, 2, 4]

private theorem bfs717 : bfsCheck 10 (adjData adj717) (witnessData witness717) = true := Eq.refl true

private theorem scores717 : scoresCheck 10 2 (witnessData witness717) scaled717.toList = true := Eq.refl true

private theorem margin717 : marginCheck 10 (adjData adj717) scaled717.toList = true := Eq.refl true

private def vertices717 : Vector code717.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code717.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code717.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code717.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code717.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code717.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code717.extra 4))⟩]

private def edges717 : List (code717.Vertex × code717.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code717.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code717.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code717.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code717.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code717.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code717.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code717.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code717.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code717.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code717.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code717.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code717.extra 4))⟩, Sum.inl 3)]

private theorem increasing717 : MostafaCompact.increasing (vertices717.toList.map (vertexKey code717)) = true := Eq.refl true

private theorem verticesChecked717 : (letI := codeOrder code717; vertexVector code717.Vertex) = vertices717 :=
  vertexVector_of_increasing code717 vertices717 increasing717

private theorem edgesChecked717 : ((orderedEdges code717) == edges717) = true := Eq.refl true

private theorem adjRaw717 : ((predecessorsFrom code717 vertices717 edges717).toList == adj717.toList) = true := Eq.refl true

private theorem adjChecked717 : (letI := codeOrder code717; indexedPredecessors code717.graph) = adj717 := by
  rw [← predecessorsFrom_eq, verticesChecked717, beq_iff_eq.mp edgesChecked717]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw717)

private theorem serial717 : serialCode code717 = [18, 288, 305, 560, 563] := Eq.refl [18, 288, 305, 560, 563]

private theorem decoded717 : decodeKey 4 [18, 288, 305, 560, 563] = some code717 := by
  rw [← serial717]
  exact decodeKey_serial code717 (by decide) (by decide +kernel)

private def code718 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 1, 1, 2].get⟩

private def adj718 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 7, 8], [6, 7, 9], [2, 5], [4, 5], [4, 9], [5, 8]]

private def witness718 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (5, 1), (5, 1), (6, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (4, 1), (4, 1), (5, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled718 : Vector Nat 10 := #v[0, 16, 39, 28, 23, 11, 12, 2, 6, 3]

private theorem bfs718 : bfsCheck 10 (adjData adj718) (witnessData witness718) = true := Eq.refl true

private theorem scores718 : scoresCheck 10 2 (witnessData witness718) scaled718.toList = true := Eq.refl true

private theorem margin718 : marginCheck 10 (adjData adj718) scaled718.toList = true := Eq.refl true

private def vertices718 : Vector code718.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code718.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code718.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code718.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code718.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code718.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code718.extra 4))⟩]

private def edges718 : List (code718.Vertex × code718.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code718.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code718.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code718.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code718.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code718.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code718.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code718.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code718.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code718.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code718.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code718.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code718.extra 4))⟩, Sum.inl 3)]

private theorem increasing718 : MostafaCompact.increasing (vertices718.toList.map (vertexKey code718)) = true := Eq.refl true

private theorem verticesChecked718 : (letI := codeOrder code718; vertexVector code718.Vertex) = vertices718 :=
  vertexVector_of_increasing code718 vertices718 increasing718

private theorem edgesChecked718 : ((orderedEdges code718) == edges718) = true := Eq.refl true

private theorem adjRaw718 : ((predecessorsFrom code718 vertices718 edges718).toList == adj718.toList) = true := Eq.refl true

private theorem adjChecked718 : (letI := codeOrder code718; indexedPredecessors code718.graph) = adj718 := by
  rw [← predecessorsFrom_eq, verticesChecked718, beq_iff_eq.mp edgesChecked718]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw718)

private theorem serial718 : serialCode code718 = [18, 288, 305, 561, 562] := Eq.refl [18, 288, 305, 561, 562]

private theorem decoded718 : decodeKey 4 [18, 288, 305, 561, 562] = some code718 := by
  rw [← serial718]
  exact decodeKey_serial code718 (by decide) (by decide +kernel)

private def code719 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 2, 0, 2].get⟩

private def adj719 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 5, 8], [4, 7, 9], [2, 7], [5, 6], [4, 9], [5, 8]]

private def witness719 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (5, 1), (5, 1), (6, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (4, 1), (4, 1), (5, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 2), (3, 1), (3, 2), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 2), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled719 : Vector Nat 10 := #v[0, 16, 40, 28, 28, 13, 8, 4, 5, 2]

private theorem bfs719 : bfsCheck 10 (adjData adj719) (witnessData witness719) = true := Eq.refl true

private theorem scores719 : scoresCheck 10 2 (witnessData witness719) scaled719.toList = true := Eq.refl true

private theorem margin719 : marginCheck 10 (adjData adj719) scaled719.toList = true := Eq.refl true

private def vertices719 : Vector code719.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code719.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code719.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code719.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code719.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code719.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code719.extra 4))⟩]

private def edges719 : List (code719.Vertex × code719.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code719.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code719.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code719.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code719.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code719.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code719.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code719.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code719.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code719.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code719.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code719.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code719.extra 4))⟩, Sum.inl 3)]

private theorem increasing719 : MostafaCompact.increasing (vertices719.toList.map (vertexKey code719)) = true := Eq.refl true

private theorem verticesChecked719 : (letI := codeOrder code719; vertexVector code719.Vertex) = vertices719 :=
  vertexVector_of_increasing code719 vertices719 increasing719

private theorem edgesChecked719 : ((orderedEdges code719) == edges719) = true := Eq.refl true

private theorem adjRaw719 : ((predecessorsFrom code719 vertices719 edges719).toList == adj719.toList) = true := Eq.refl true

private theorem adjChecked719 : (letI := codeOrder code719; indexedPredecessors code719.graph) = adj719 := by
  rw [← predecessorsFrom_eq, verticesChecked719, beq_iff_eq.mp edgesChecked719]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw719)

private theorem serial719 : serialCode code719 = [18, 288, 306, 560, 562] := Eq.refl [18, 288, 306, 560, 562]

private theorem decoded719 : decodeKey 4 [18, 288, 306, 560, 562] = some code719 := by
  rw [← serial719]
  exact decodeKey_serial code719 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 708).take 12 = [[17, 289, 305, 560, 563], [17, 289, 305, 561, 562], [17, 289, 306, 560, 562], [17, 289, 306, 561, 561], [17, 289, 307, 560, 561], [17, 290, 306, 560, 561], [18, 288, 304, 560, 564], [18, 288, 304, 561, 563], [18, 288, 304, 562, 562], [18, 288, 305, 560, 563], [18, 288, 305, 561, 562], [18, 288, 306, 560, 562]] :=
  Eq.refl [[17, 289, 305, 560, 563], [17, 289, 305, 561, 562], [17, 289, 306, 560, 562], [17, 289, 306, 561, 561], [17, 289, 307, 560, 561], [17, 290, 306, 560, 561], [18, 288, 304, 560, 564], [18, 288, 304, 561, 563], [18, 288, 304, 562, 562], [18, 288, 305, 560, 563], [18, 288, 305, 561, 562], [18, 288, 306, 560, 562]]

theorem slice708 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 708 12 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded708 (MostafaFinal.strict_of_compact code708 adj708 witness708
    scaled708 2 adjChecked708.symm bfs708 scores708 margin708)
  (scoresOn_cons decoded709 (MostafaFinal.strict_of_compact code709 adj709 witness709
    scaled709 2 adjChecked709.symm bfs709 scores709 margin709)
  (scoresOn_cons decoded710 (MostafaFinal.strict_of_compact code710 adj710 witness710
    scaled710 6 adjChecked710.symm bfs710 scores710 margin710)
  (scoresOn_cons decoded711 (MostafaFinal.strict_of_compact code711 adj711 witness711
    scaled711 2 adjChecked711.symm bfs711 scores711 margin711)
  (scoresOn_cons decoded712 (MostafaFinal.strict_of_compact code712 adj712 witness712
    scaled712 2 adjChecked712.symm bfs712 scores712 margin712)
  (scoresOn_cons decoded713 (MostafaFinal.strict_of_compact code713 adj713 witness713
    scaled713 2 adjChecked713.symm bfs713 scores713 margin713)
  (scoresOn_cons decoded714 (MostafaFinal.strict_of_compact code714 adj714 witness714
    scaled714 2 adjChecked714.symm bfs714 scores714 margin714)
  (scoresOn_cons decoded715 (MostafaFinal.strict_of_compact code715 adj715 witness715
    scaled715 6 adjChecked715.symm bfs715 scores715 margin715)
  (scoresOn_cons decoded716 (MostafaFinal.strict_of_compact code716 adj716 witness716
    scaled716 2 adjChecked716.symm bfs716 scores716 margin716)
  (scoresOn_cons decoded717 (MostafaFinal.strict_of_compact code717 adj717 witness717
    scaled717 2 adjChecked717.symm bfs717 scores717 margin717)
  (scoresOn_cons decoded718 (MostafaFinal.strict_of_compact code718 adj718 witness718
    scaled718 2 adjChecked718.symm bfs718 scores718 margin718)
  (scoresOn_cons decoded719 (MostafaFinal.strict_of_compact code719 adj719 witness719
    scaled719 2 adjChecked719.symm bfs719 scores719 margin719)
  (scoresOn_nil 4)))))))))))))

end Orbit4At708N12Extra
