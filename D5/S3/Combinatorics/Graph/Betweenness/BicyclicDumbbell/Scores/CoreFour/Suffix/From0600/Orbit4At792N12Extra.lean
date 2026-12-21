/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From0600/Orbit4At792N12Extra
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 792 through 803. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At792N12Extra

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code792 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 3, 1, 1].get⟩

private def adj792 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2], [1, 4, 6], [4, 9, 10], [2, 3], [8, 9, 10], [2, 7], [6, 8], [5, 7], [3, 5], [3, 5]]

private def witness792 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (6, 3), (3, 1), (4, 1), (5, 1), (5, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (5, 3), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (4, 3), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2), (3, 1), (4, 3), (3, 2), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (3, 1), (4, 3), (2, 1), (2, 1)], #v[(6, 3), (5, 3), (4, 3), (2, 2), (3, 2), (0, 1), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 2), (4, 2)], #v[(4, 1), (3, 1), (2, 1), (4, 3), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 2), (4, 3), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (0, 1), (2, 2)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (2, 2), (0, 1)]]

private def scaled792 : Vector Nat 11 := #v[0, 54, 124, 79, 80, 47, 52, 44, 40, 19, 19]

private theorem bfs792 : bfsCheck 11 (adjData adj792) (witnessData witness792) = true := Eq.refl true

private theorem scores792 : scoresCheck 11 6 (witnessData witness792) scaled792.toList = true := Eq.refl true

private theorem margin792 : marginCheck 11 (adjData adj792) scaled792.toList = true := Eq.refl true

private def vertices792 : Vector code792.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code792.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code792.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code792.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code792.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code792.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code792.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code792.extra 4))⟩]

private def edges792 : List (code792.Vertex × code792.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code792.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code792.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code792.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code792.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code792.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code792.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code792.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code792.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code792.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code792.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code792.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code792.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code792.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code792.extra 4))⟩, Sum.inl 3)]

private theorem increasing792 : MostafaCompact.increasing (vertices792.toList.map (vertexKey code792)) = true := Eq.refl true

private theorem verticesChecked792 : (letI := codeOrder code792; vertexVector code792.Vertex) = vertices792 :=
  vertexVector_of_increasing code792 vertices792 increasing792

private theorem edgesChecked792 : ((orderedEdges code792) == edges792) = true := Eq.refl true

private theorem adjRaw792 : ((predecessorsFrom code792 vertices792 edges792).toList == adj792.toList) = true := Eq.refl true

private theorem adjChecked792 : (letI := codeOrder code792; indexedPredecessors code792.graph) = adj792 := by
  rw [← predecessorsFrom_eq, verticesChecked792, beq_iff_eq.mp edgesChecked792]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw792)

private theorem serial792 : serialCode code792 = [17, 289, 307, 561, 561] := Eq.refl [17, 289, 307, 561, 561]

private theorem decoded792 : decodeKey 4 [17, 289, 307, 561, 561] = some code792 := by
  rw [← serial792]
  exact decodeKey_serial code792 (by decide) (by decide +kernel)

private def code793 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 4, 0, 1].get⟩

private def adj793 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2], [1, 4, 6], [4, 5, 10], [2, 3], [3, 9, 10], [2, 7], [6, 8], [7, 9], [5, 8], [3, 5]]

private def witness793 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 2), (3, 1), (2, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (4, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (4, 2), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (0, 1)]]

private def scaled793 : Vector Nat 11 := #v[0, 18, 43, 25, 27, 17, 19, 15, 13, 13, 0]

private theorem bfs793 : bfsCheck 11 (adjData adj793) (witnessData witness793) = true := Eq.refl true

private theorem scores793 : scoresCheck 11 2 (witnessData witness793) scaled793.toList = true := Eq.refl true

private theorem margin793 : marginCheck 11 (adjData adj793) scaled793.toList = true := Eq.refl true

private def vertices793 : Vector code793.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code793.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code793.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code793.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code793.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code793.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code793.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code793.extra 4))⟩]

private def edges793 : List (code793.Vertex × code793.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code793.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code793.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code793.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code793.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code793.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code793.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code793.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code793.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code793.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code793.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code793.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code793.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code793.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code793.extra 4))⟩, Sum.inl 3)]

private theorem increasing793 : MostafaCompact.increasing (vertices793.toList.map (vertexKey code793)) = true := Eq.refl true

private theorem verticesChecked793 : (letI := codeOrder code793; vertexVector code793.Vertex) = vertices793 :=
  vertexVector_of_increasing code793 vertices793 increasing793

private theorem edgesChecked793 : ((orderedEdges code793) == edges793) = true := Eq.refl true

private theorem adjRaw793 : ((predecessorsFrom code793 vertices793 edges793).toList == adj793.toList) = true := Eq.refl true

private theorem adjChecked793 : (letI := codeOrder code793; indexedPredecessors code793.graph) = adj793 := by
  rw [← predecessorsFrom_eq, verticesChecked793, beq_iff_eq.mp edgesChecked793]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw793)

private theorem serial793 : serialCode code793 = [17, 289, 308, 560, 561] := Eq.refl [17, 289, 308, 560, 561]

private theorem decoded793 : decodeKey 4 [17, 289, 308, 560, 561] = some code793 := by
  rw [← serial793]
  exact decodeKey_serial code793 (by decide) (by decide +kernel)

private def code794 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 2, 2, 0, 2].get⟩

private def adj794 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2], [1, 4, 7], [5, 6, 9], [2, 6], [3, 8, 10], [3, 4], [2, 8], [5, 7], [3, 10], [5, 9]]

private def witness794 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (3, 1), (5, 1), (4, 1), (3, 1), (4, 1), (6, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 1), (5, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 2)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 2)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (2, 1), (3, 2)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (1, 1), (3, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (3, 1), (2, 2), (2, 1), (4, 2), (3, 2), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 2), (4, 2), (1, 1), (3, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled794 : Vector Nat 11 := #v[0, 18, 38, 23, 20, 23, 20, 20, 20, 3, 3]

private theorem bfs794 : bfsCheck 11 (adjData adj794) (witnessData witness794) = true := Eq.refl true

private theorem scores794 : scoresCheck 11 2 (witnessData witness794) scaled794.toList = true := Eq.refl true

private theorem margin794 : marginCheck 11 (adjData adj794) scaled794.toList = true := Eq.refl true

private def vertices794 : Vector code794.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code794.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code794.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code794.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code794.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code794.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code794.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code794.extra 4))⟩]

private def edges794 : List (code794.Vertex × code794.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code794.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code794.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code794.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code794.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code794.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code794.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code794.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code794.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code794.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code794.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code794.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code794.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code794.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code794.extra 4))⟩, Sum.inl 3)]

private theorem increasing794 : MostafaCompact.increasing (vertices794.toList.map (vertexKey code794)) = true := Eq.refl true

private theorem verticesChecked794 : (letI := codeOrder code794; vertexVector code794.Vertex) = vertices794 :=
  vertexVector_of_increasing code794 vertices794 increasing794

private theorem edgesChecked794 : ((orderedEdges code794) == edges794) = true := Eq.refl true

private theorem adjRaw794 : ((predecessorsFrom code794 vertices794 edges794).toList == adj794.toList) = true := Eq.refl true

private theorem adjChecked794 : (letI := codeOrder code794; indexedPredecessors code794.graph) = adj794 := by
  rw [← predecessorsFrom_eq, verticesChecked794, beq_iff_eq.mp edgesChecked794]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw794)

private theorem serial794 : serialCode code794 = [17, 290, 306, 560, 562] := Eq.refl [17, 290, 306, 560, 562]

private theorem decoded794 : decodeKey 4 [17, 290, 306, 560, 562] = some code794 := by
  rw [← serial794]
  exact decodeKey_serial code794 (by decide) (by decide +kernel)

private def code795 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 2, 2, 1, 1].get⟩

private def adj795 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2], [1, 4, 7], [6, 9, 10], [2, 6], [8, 9, 10], [3, 4], [2, 8], [5, 7], [3, 5], [3, 5]]

private def witness795 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (3, 1), (5, 1), (4, 1), (3, 1), (4, 1), (6, 2), (6, 2)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 1), (5, 2), (5, 2)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (4, 2), (4, 2)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (2, 1), (2, 2), (1, 1), (4, 3), (3, 2), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (4, 3), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 2), (4, 3), (0, 1), (3, 2), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (0, 1), (3, 1), (4, 3), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 3), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 2), (3, 1), (1, 1), (4, 3), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(6, 2), (5, 2), (4, 2), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (0, 1), (2, 2)], #v[(6, 2), (5, 2), (4, 2), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (2, 2), (0, 1)]]

private def scaled795 : Vector Nat 11 := #v[0, 54, 120, 59, 64, 59, 60, 64, 60, 15, 15]

private theorem bfs795 : bfsCheck 11 (adjData adj795) (witnessData witness795) = true := Eq.refl true

private theorem scores795 : scoresCheck 11 6 (witnessData witness795) scaled795.toList = true := Eq.refl true

private theorem margin795 : marginCheck 11 (adjData adj795) scaled795.toList = true := Eq.refl true

private def vertices795 : Vector code795.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code795.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code795.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code795.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code795.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code795.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code795.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code795.extra 4))⟩]

private def edges795 : List (code795.Vertex × code795.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code795.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code795.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code795.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code795.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code795.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code795.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code795.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code795.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code795.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code795.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code795.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code795.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code795.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code795.extra 4))⟩, Sum.inl 3)]

private theorem increasing795 : MostafaCompact.increasing (vertices795.toList.map (vertexKey code795)) = true := Eq.refl true

private theorem verticesChecked795 : (letI := codeOrder code795; vertexVector code795.Vertex) = vertices795 :=
  vertexVector_of_increasing code795 vertices795 increasing795

private theorem edgesChecked795 : ((orderedEdges code795) == edges795) = true := Eq.refl true

private theorem adjRaw795 : ((predecessorsFrom code795 vertices795 edges795).toList == adj795.toList) = true := Eq.refl true

private theorem adjChecked795 : (letI := codeOrder code795; indexedPredecessors code795.graph) = adj795 := by
  rw [← predecessorsFrom_eq, verticesChecked795, beq_iff_eq.mp edgesChecked795]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw795)

private theorem serial795 : serialCode code795 = [17, 290, 306, 561, 561] := Eq.refl [17, 290, 306, 561, 561]

private theorem decoded795 : decodeKey 4 [17, 290, 306, 561, 561] = some code795 := by
  rw [← serial795]
  exact decodeKey_serial code795 (by decide) (by decide +kernel)

private def code796 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 2, 3, 0, 1].get⟩

private def adj796 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2], [1, 4, 7], [5, 6, 10], [2, 6], [3, 9, 10], [3, 4], [2, 8], [7, 9], [5, 8], [3, 5]]

private def witness796 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (3, 1), (6, 2), (4, 1), (3, 1), (4, 1), (5, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (5, 2), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (4, 2), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 2), (5, 2), (4, 2), (1, 1), (3, 1), (0, 1), (2, 1), (3, 1), (2, 1), (1, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 2), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (4, 2), (1, 1), (0, 1), (1, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 2), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (4, 1), (3, 1), (2, 1), (0, 1)]]

private def scaled796 : Vector Nat 11 := #v[0, 18, 41, 21, 25, 15, 23, 19, 17, 15, 0]

private theorem bfs796 : bfsCheck 11 (adjData adj796) (witnessData witness796) = true := Eq.refl true

private theorem scores796 : scoresCheck 11 2 (witnessData witness796) scaled796.toList = true := Eq.refl true

private theorem margin796 : marginCheck 11 (adjData adj796) scaled796.toList = true := Eq.refl true

private def vertices796 : Vector code796.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code796.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code796.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code796.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code796.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code796.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code796.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code796.extra 4))⟩]

private def edges796 : List (code796.Vertex × code796.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code796.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code796.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code796.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code796.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code796.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code796.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code796.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code796.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code796.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code796.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code796.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code796.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code796.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code796.extra 4))⟩, Sum.inl 3)]

private theorem increasing796 : MostafaCompact.increasing (vertices796.toList.map (vertexKey code796)) = true := Eq.refl true

private theorem verticesChecked796 : (letI := codeOrder code796; vertexVector code796.Vertex) = vertices796 :=
  vertexVector_of_increasing code796 vertices796 increasing796

private theorem edgesChecked796 : ((orderedEdges code796) == edges796) = true := Eq.refl true

private theorem adjRaw796 : ((predecessorsFrom code796 vertices796 edges796).toList == adj796.toList) = true := Eq.refl true

private theorem adjChecked796 : (letI := codeOrder code796; indexedPredecessors code796.graph) = adj796 := by
  rw [← predecessorsFrom_eq, verticesChecked796, beq_iff_eq.mp edgesChecked796]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw796)

private theorem serial796 : serialCode code796 = [17, 290, 307, 560, 561] := Eq.refl [17, 290, 307, 560, 561]

private theorem decoded796 : decodeKey 4 [17, 290, 307, 560, 561] = some code796 := by
  rw [← serial796]
  exact decodeKey_serial code796 (by decide) (by decide +kernel)

private def code797 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 0, 0, 5].get⟩

private def adj797 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [3, 4, 5], [1, 2], [2, 5, 6], [2, 4, 10], [4, 7], [6, 8], [7, 9], [8, 10], [5, 9]]

private def witness797 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled797 : Vector Nat 11 := #v[0, 18, 42, 32, 26, 26, 18, 10, 6, 10, 18]

private theorem bfs797 : bfsCheck 11 (adjData adj797) (witnessData witness797) = true := Eq.refl true

private theorem scores797 : scoresCheck 11 2 (witnessData witness797) scaled797.toList = true := Eq.refl true

private theorem margin797 : marginCheck 11 (adjData adj797) scaled797.toList = true := Eq.refl true

private def vertices797 : Vector code797.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code797.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code797.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code797.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code797.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code797.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code797.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code797.extra 4))⟩]

private def edges797 : List (code797.Vertex × code797.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code797.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code797.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code797.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code797.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code797.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code797.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code797.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code797.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code797.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code797.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code797.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code797.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code797.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code797.extra 4))⟩, Sum.inl 3)]

private theorem increasing797 : MostafaCompact.increasing (vertices797.toList.map (vertexKey code797)) = true := Eq.refl true

private theorem verticesChecked797 : (letI := codeOrder code797; vertexVector code797.Vertex) = vertices797 :=
  vertexVector_of_increasing code797 vertices797 increasing797

private theorem edgesChecked797 : ((orderedEdges code797) == edges797) = true := Eq.refl true

private theorem adjRaw797 : ((predecessorsFrom code797 vertices797 edges797).toList == adj797.toList) = true := Eq.refl true

private theorem adjChecked797 : (letI := codeOrder code797; indexedPredecessors code797.graph) = adj797 := by
  rw [← predecessorsFrom_eq, verticesChecked797, beq_iff_eq.mp edgesChecked797]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw797)

private theorem serial797 : serialCode code797 = [18, 288, 304, 560, 565] := Eq.refl [18, 288, 304, 560, 565]

private theorem decoded797 : decodeKey 4 [18, 288, 304, 560, 565] = some code797 := by
  rw [← serial797]
  exact decodeKey_serial code797 (by decide) (by decide +kernel)

private def code798 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 0, 1, 4].get⟩

private def adj798 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [3, 4, 5], [1, 2], [2, 6, 7], [2, 6, 10], [4, 5], [4, 8], [7, 9], [8, 10], [5, 9]]

private def witness798 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (4, 1), (5, 2), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 2), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 2), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 2), (1, 1), (1, 1), (2, 1), (3, 1), (3, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 2), (0, 1), (1, 1), (3, 2), (3, 1), (2, 1), (1, 1)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 2), (1, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled798 : Vector Nat 11 := #v[0, 18, 45, 32, 26, 26, 3, 14, 6, 6, 14]

private theorem bfs798 : bfsCheck 11 (adjData adj798) (witnessData witness798) = true := Eq.refl true

private theorem scores798 : scoresCheck 11 2 (witnessData witness798) scaled798.toList = true := Eq.refl true

private theorem margin798 : marginCheck 11 (adjData adj798) scaled798.toList = true := Eq.refl true

private def vertices798 : Vector code798.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code798.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code798.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code798.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code798.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code798.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code798.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code798.extra 4))⟩]

private def edges798 : List (code798.Vertex × code798.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code798.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code798.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code798.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code798.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code798.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code798.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code798.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code798.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code798.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code798.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code798.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code798.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code798.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code798.extra 4))⟩, Sum.inl 3)]

private theorem increasing798 : MostafaCompact.increasing (vertices798.toList.map (vertexKey code798)) = true := Eq.refl true

private theorem verticesChecked798 : (letI := codeOrder code798; vertexVector code798.Vertex) = vertices798 :=
  vertexVector_of_increasing code798 vertices798 increasing798

private theorem edgesChecked798 : ((orderedEdges code798) == edges798) = true := Eq.refl true

private theorem adjRaw798 : ((predecessorsFrom code798 vertices798 edges798).toList == adj798.toList) = true := Eq.refl true

private theorem adjChecked798 : (letI := codeOrder code798; indexedPredecessors code798.graph) = adj798 := by
  rw [← predecessorsFrom_eq, verticesChecked798, beq_iff_eq.mp edgesChecked798]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw798)

private theorem serial798 : serialCode code798 = [18, 288, 304, 561, 564] := Eq.refl [18, 288, 304, 561, 564]

private theorem decoded798 : decodeKey 4 [18, 288, 304, 561, 564] = some code798 := by
  rw [← serial798]
  exact decodeKey_serial code798 (by decide) (by decide +kernel)

private def code799 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 0, 2, 3].get⟩

private def adj799 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [3, 4, 5], [1, 2], [2, 6, 8], [2, 7, 10], [4, 7], [5, 6], [4, 9], [8, 10], [5, 9]]

private def witness799 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (4, 1), (5, 1), (5, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 2), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 2), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled799 : Vector Nat 11 := #v[0, 18, 46, 32, 27, 27, 4, 4, 9, 4, 9]

private theorem bfs799 : bfsCheck 11 (adjData adj799) (witnessData witness799) = true := Eq.refl true

private theorem scores799 : scoresCheck 11 2 (witnessData witness799) scaled799.toList = true := Eq.refl true

private theorem margin799 : marginCheck 11 (adjData adj799) scaled799.toList = true := Eq.refl true

private def vertices799 : Vector code799.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code799.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code799.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code799.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code799.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code799.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code799.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code799.extra 4))⟩]

private def edges799 : List (code799.Vertex × code799.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code799.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code799.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code799.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code799.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code799.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code799.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code799.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code799.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code799.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code799.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code799.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code799.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code799.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code799.extra 4))⟩, Sum.inl 3)]

private theorem increasing799 : MostafaCompact.increasing (vertices799.toList.map (vertexKey code799)) = true := Eq.refl true

private theorem verticesChecked799 : (letI := codeOrder code799; vertexVector code799.Vertex) = vertices799 :=
  vertexVector_of_increasing code799 vertices799 increasing799

private theorem edgesChecked799 : ((orderedEdges code799) == edges799) = true := Eq.refl true

private theorem adjRaw799 : ((predecessorsFrom code799 vertices799 edges799).toList == adj799.toList) = true := Eq.refl true

private theorem adjChecked799 : (letI := codeOrder code799; indexedPredecessors code799.graph) = adj799 := by
  rw [← predecessorsFrom_eq, verticesChecked799, beq_iff_eq.mp edgesChecked799]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw799)

private theorem serial799 : serialCode code799 = [18, 288, 304, 562, 563] := Eq.refl [18, 288, 304, 562, 563]

private theorem decoded799 : decodeKey 4 [18, 288, 304, 562, 563] = some code799 := by
  rw [← serial799]
  exact decodeKey_serial code799 (by decide) (by decide +kernel)

private def code800 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 1, 0, 4].get⟩

private def adj800 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 5, 7], [4, 6, 10], [2, 5], [4, 8], [7, 9], [8, 10], [5, 9]]

private def witness800 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 1), (7, 3), (6, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (6, 3), (5, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (4, 3), (3, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 3), (4, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 2), (1, 1), (0, 1), (3, 2), (4, 3), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 2), (4, 3), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 3), (6, 3), (4, 3), (5, 3), (3, 2), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled800 : Vector Nat 11 := #v[0, 54, 134, 96, 110, 74, 32, 48, 20, 14, 36]

private theorem bfs800 : bfsCheck 11 (adjData adj800) (witnessData witness800) = true := Eq.refl true

private theorem scores800 : scoresCheck 11 6 (witnessData witness800) scaled800.toList = true := Eq.refl true

private theorem margin800 : marginCheck 11 (adjData adj800) scaled800.toList = true := Eq.refl true

private def vertices800 : Vector code800.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code800.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code800.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code800.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code800.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code800.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code800.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code800.extra 4))⟩]

private def edges800 : List (code800.Vertex × code800.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code800.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code800.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code800.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code800.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code800.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code800.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code800.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code800.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code800.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code800.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code800.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code800.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code800.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code800.extra 4))⟩, Sum.inl 3)]

private theorem increasing800 : MostafaCompact.increasing (vertices800.toList.map (vertexKey code800)) = true := Eq.refl true

private theorem verticesChecked800 : (letI := codeOrder code800; vertexVector code800.Vertex) = vertices800 :=
  vertexVector_of_increasing code800 vertices800 increasing800

private theorem edgesChecked800 : ((orderedEdges code800) == edges800) = true := Eq.refl true

private theorem adjRaw800 : ((predecessorsFrom code800 vertices800 edges800).toList == adj800.toList) = true := Eq.refl true

private theorem adjChecked800 : (letI := codeOrder code800; indexedPredecessors code800.graph) = adj800 := by
  rw [← predecessorsFrom_eq, verticesChecked800, beq_iff_eq.mp edgesChecked800]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw800)

private theorem serial800 : serialCode code800 = [18, 288, 305, 560, 564] := Eq.refl [18, 288, 305, 560, 564]

private theorem decoded800 : decodeKey 4 [18, 288, 305, 560, 564] = some code800 := by
  rw [← serial800]
  exact decodeKey_serial code800 (by decide) (by decide +kernel)

private def code801 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 1, 1, 3].get⟩

private def adj801 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 7, 8], [6, 7, 10], [2, 5], [4, 5], [4, 9], [8, 10], [5, 9]]

private def witness801 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (5, 1), (5, 1), (6, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (4, 1), (4, 1), (5, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 2), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (2, 1), (3, 1), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 2), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled801 : Vector Nat 11 := #v[0, 18, 46, 32, 30, 18, 16, 4, 12, 4, 6]

private theorem bfs801 : bfsCheck 11 (adjData adj801) (witnessData witness801) = true := Eq.refl true

private theorem scores801 : scoresCheck 11 2 (witnessData witness801) scaled801.toList = true := Eq.refl true

private theorem margin801 : marginCheck 11 (adjData adj801) scaled801.toList = true := Eq.refl true

private def vertices801 : Vector code801.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code801.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code801.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code801.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code801.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code801.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code801.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code801.extra 4))⟩]

private def edges801 : List (code801.Vertex × code801.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code801.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code801.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code801.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code801.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code801.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code801.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code801.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code801.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code801.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code801.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code801.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code801.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code801.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code801.extra 4))⟩, Sum.inl 3)]

private theorem increasing801 : MostafaCompact.increasing (vertices801.toList.map (vertexKey code801)) = true := Eq.refl true

private theorem verticesChecked801 : (letI := codeOrder code801; vertexVector code801.Vertex) = vertices801 :=
  vertexVector_of_increasing code801 vertices801 increasing801

private theorem edgesChecked801 : ((orderedEdges code801) == edges801) = true := Eq.refl true

private theorem adjRaw801 : ((predecessorsFrom code801 vertices801 edges801).toList == adj801.toList) = true := Eq.refl true

private theorem adjChecked801 : (letI := codeOrder code801; indexedPredecessors code801.graph) = adj801 := by
  rw [← predecessorsFrom_eq, verticesChecked801, beq_iff_eq.mp edgesChecked801]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw801)

private theorem serial801 : serialCode code801 = [18, 288, 305, 561, 563] := Eq.refl [18, 288, 305, 561, 563]

private theorem decoded801 : decodeKey 4 [18, 288, 305, 561, 563] = some code801 := by
  rw [← serial801]
  exact decodeKey_serial code801 (by decide) (by decide +kernel)

private def code802 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 1, 2, 2].get⟩

private def adj802 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 7, 9], [6, 8, 10], [2, 5], [4, 8], [5, 7], [4, 10], [5, 9]]

private def witness802 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (5, 1), (6, 2), (5, 1), (6, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 3), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 3), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled802 : Vector Nat 11 := #v[0, 54, 140, 96, 90, 54, 50, 23, 14, 23, 14]

private theorem bfs802 : bfsCheck 11 (adjData adj802) (witnessData witness802) = true := Eq.refl true

private theorem scores802 : scoresCheck 11 6 (witnessData witness802) scaled802.toList = true := Eq.refl true

private theorem margin802 : marginCheck 11 (adjData adj802) scaled802.toList = true := Eq.refl true

private def vertices802 : Vector code802.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code802.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code802.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code802.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code802.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code802.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code802.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code802.extra 4))⟩]

private def edges802 : List (code802.Vertex × code802.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code802.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code802.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code802.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code802.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code802.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code802.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code802.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code802.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code802.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code802.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code802.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code802.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code802.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code802.extra 4))⟩, Sum.inl 3)]

private theorem increasing802 : MostafaCompact.increasing (vertices802.toList.map (vertexKey code802)) = true := Eq.refl true

private theorem verticesChecked802 : (letI := codeOrder code802; vertexVector code802.Vertex) = vertices802 :=
  vertexVector_of_increasing code802 vertices802 increasing802

private theorem edgesChecked802 : ((orderedEdges code802) == edges802) = true := Eq.refl true

private theorem adjRaw802 : ((predecessorsFrom code802 vertices802 edges802).toList == adj802.toList) = true := Eq.refl true

private theorem adjChecked802 : (letI := codeOrder code802; indexedPredecessors code802.graph) = adj802 := by
  rw [← predecessorsFrom_eq, verticesChecked802, beq_iff_eq.mp edgesChecked802]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw802)

private theorem serial802 : serialCode code802 = [18, 288, 305, 562, 562] := Eq.refl [18, 288, 305, 562, 562]

private theorem decoded802 : decodeKey 4 [18, 288, 305, 562, 562] = some code802 := by
  rw [← serial802]
  exact decodeKey_serial code802 (by decide) (by decide +kernel)

private def code803 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 2, 0, 3].get⟩

private def adj803 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 5, 8], [4, 7, 10], [2, 7], [5, 6], [4, 9], [8, 10], [5, 9]]

private def witness803 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (5, 1), (5, 1), (6, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (4, 1), (4, 1), (5, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (2, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled803 : Vector Nat 11 := #v[0, 18, 47, 32, 39, 21, 8, 5, 11, 2, 5]

private theorem bfs803 : bfsCheck 11 (adjData adj803) (witnessData witness803) = true := Eq.refl true

private theorem scores803 : scoresCheck 11 2 (witnessData witness803) scaled803.toList = true := Eq.refl true

private theorem margin803 : marginCheck 11 (adjData adj803) scaled803.toList = true := Eq.refl true

private def vertices803 : Vector code803.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code803.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code803.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code803.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code803.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code803.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code803.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code803.extra 4))⟩]

private def edges803 : List (code803.Vertex × code803.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code803.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code803.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code803.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code803.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code803.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code803.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code803.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code803.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code803.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code803.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code803.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code803.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code803.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code803.extra 4))⟩, Sum.inl 3)]

private theorem increasing803 : MostafaCompact.increasing (vertices803.toList.map (vertexKey code803)) = true := Eq.refl true

private theorem verticesChecked803 : (letI := codeOrder code803; vertexVector code803.Vertex) = vertices803 :=
  vertexVector_of_increasing code803 vertices803 increasing803

private theorem edgesChecked803 : ((orderedEdges code803) == edges803) = true := Eq.refl true

private theorem adjRaw803 : ((predecessorsFrom code803 vertices803 edges803).toList == adj803.toList) = true := Eq.refl true

private theorem adjChecked803 : (letI := codeOrder code803; indexedPredecessors code803.graph) = adj803 := by
  rw [← predecessorsFrom_eq, verticesChecked803, beq_iff_eq.mp edgesChecked803]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw803)

private theorem serial803 : serialCode code803 = [18, 288, 306, 560, 563] := Eq.refl [18, 288, 306, 560, 563]

private theorem decoded803 : decodeKey 4 [18, 288, 306, 560, 563] = some code803 := by
  rw [← serial803]
  exact decodeKey_serial code803 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 792).take 12 = [[17, 289, 307, 561, 561], [17, 289, 308, 560, 561], [17, 290, 306, 560, 562], [17, 290, 306, 561, 561], [17, 290, 307, 560, 561], [18, 288, 304, 560, 565], [18, 288, 304, 561, 564], [18, 288, 304, 562, 563], [18, 288, 305, 560, 564], [18, 288, 305, 561, 563], [18, 288, 305, 562, 562], [18, 288, 306, 560, 563]] :=
  Eq.refl [[17, 289, 307, 561, 561], [17, 289, 308, 560, 561], [17, 290, 306, 560, 562], [17, 290, 306, 561, 561], [17, 290, 307, 560, 561], [18, 288, 304, 560, 565], [18, 288, 304, 561, 564], [18, 288, 304, 562, 563], [18, 288, 305, 560, 564], [18, 288, 305, 561, 563], [18, 288, 305, 562, 562], [18, 288, 306, 560, 563]]

theorem slice792 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 792 12 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded792 (MostafaFinal.strict_of_compact code792 adj792 witness792
    scaled792 6 adjChecked792.symm bfs792 scores792 margin792)
  (scoresOn_cons decoded793 (MostafaFinal.strict_of_compact code793 adj793 witness793
    scaled793 2 adjChecked793.symm bfs793 scores793 margin793)
  (scoresOn_cons decoded794 (MostafaFinal.strict_of_compact code794 adj794 witness794
    scaled794 2 adjChecked794.symm bfs794 scores794 margin794)
  (scoresOn_cons decoded795 (MostafaFinal.strict_of_compact code795 adj795 witness795
    scaled795 6 adjChecked795.symm bfs795 scores795 margin795)
  (scoresOn_cons decoded796 (MostafaFinal.strict_of_compact code796 adj796 witness796
    scaled796 2 adjChecked796.symm bfs796 scores796 margin796)
  (scoresOn_cons decoded797 (MostafaFinal.strict_of_compact code797 adj797 witness797
    scaled797 2 adjChecked797.symm bfs797 scores797 margin797)
  (scoresOn_cons decoded798 (MostafaFinal.strict_of_compact code798 adj798 witness798
    scaled798 2 adjChecked798.symm bfs798 scores798 margin798)
  (scoresOn_cons decoded799 (MostafaFinal.strict_of_compact code799 adj799 witness799
    scaled799 2 adjChecked799.symm bfs799 scores799 margin799)
  (scoresOn_cons decoded800 (MostafaFinal.strict_of_compact code800 adj800 witness800
    scaled800 6 adjChecked800.symm bfs800 scores800 margin800)
  (scoresOn_cons decoded801 (MostafaFinal.strict_of_compact code801 adj801 witness801
    scaled801 2 adjChecked801.symm bfs801 scores801 margin801)
  (scoresOn_cons decoded802 (MostafaFinal.strict_of_compact code802 adj802 witness802
    scaled802 6 adjChecked802.symm bfs802 scores802 margin802)
  (scoresOn_cons decoded803 (MostafaFinal.strict_of_compact code803 adj803 witness803
    scaled803 2 adjChecked803.symm bfs803 scores803 margin803)
  (scoresOn_nil 4)))))))))))))

end Orbit4At792N12Extra
