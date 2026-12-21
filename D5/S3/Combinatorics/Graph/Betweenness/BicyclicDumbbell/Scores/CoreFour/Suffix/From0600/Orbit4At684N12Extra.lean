/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From0600/Orbit4At684N12Extra
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 684 through 695. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At684N12Extra

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code684 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 4, 1, 1].get⟩

private def adj684 : Vector (List (Fin 10)) 10 := #v[[1], [0, 2, 4], [1, 8, 9], [7, 8, 9], [1, 5], [4, 6], [5, 7], [3, 6], [2, 3], [2, 3]]

private def witness684 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 2), (2, 1), (3, 1), (4, 1), (5, 3), (3, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 2), (1, 1), (2, 1), (3, 1), (4, 3), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 2), (2, 1), (3, 1), (4, 3), (3, 2), (1, 1), (1, 1)], #v[(4, 2), (3, 2), (2, 2), (0, 1), (4, 3), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (4, 3), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 2), (4, 2)], #v[(4, 1), (3, 1), (4, 3), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(5, 3), (4, 3), (3, 2), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (0, 1), (2, 2)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (2, 2), (0, 1)]]

private def scaled684 : Vector Nat 10 := #v[0, 84, 69, 51, 42, 32, 30, 36, 20, 20]

private theorem bfs684 : bfsCheck 10 (adjData adj684) (witnessData witness684) = true := Eq.refl true

private theorem scores684 : scoresCheck 10 6 (witnessData witness684) scaled684.toList = true := Eq.refl true

private theorem margin684 : marginCheck 10 (adjData adj684) scaled684.toList = true := Eq.refl true

private def vertices684 : Vector code684.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code684.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code684.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code684.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code684.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code684.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code684.extra 4))⟩]

private def edges684 : List (code684.Vertex × code684.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code684.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code684.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code684.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code684.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code684.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code684.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code684.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code684.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code684.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code684.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code684.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code684.extra 4))⟩, Sum.inl 3)]

private theorem increasing684 : MostafaCompact.increasing (vertices684.toList.map (vertexKey code684)) = true := Eq.refl true

private theorem verticesChecked684 : (letI := codeOrder code684; vertexVector code684.Vertex) = vertices684 :=
  vertexVector_of_increasing code684 vertices684 increasing684

private theorem edgesChecked684 : ((orderedEdges code684) == edges684) = true := Eq.refl true

private theorem adjRaw684 : ((predecessorsFrom code684 vertices684 edges684).toList == adj684.toList) = true := Eq.refl true

private theorem adjChecked684 : (letI := codeOrder code684; indexedPredecessors code684.graph) = adj684 := by
  rw [← predecessorsFrom_eq, verticesChecked684, beq_iff_eq.mp edgesChecked684]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw684)

private theorem serial684 : serialCode code684 = [16, 288, 308, 561, 561] := Eq.refl [16, 288, 308, 561, 561]

private theorem decoded684 : decodeKey 4 [16, 288, 308, 561, 561] = some code684 := by
  rw [← serial684]
  exact decodeKey_serial code684 (by decide) (by decide +kernel)

private def code685 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 5, 0, 1].get⟩

private def adj685 : Vector (List (Fin 10)) 10 := #v[[1], [0, 2, 4], [1, 3, 9], [2, 8, 9], [1, 5], [4, 6], [5, 7], [6, 8], [3, 7], [2, 3]]

private def witness685 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(4, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1)], #v[(5, 2), (4, 2), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (0, 1)]]

private def scaled685 : Vector Nat 10 := #v[0, 29, 22, 18, 16, 12, 10, 11, 14, 0]

private theorem bfs685 : bfsCheck 10 (adjData adj685) (witnessData witness685) = true := Eq.refl true

private theorem scores685 : scoresCheck 10 2 (witnessData witness685) scaled685.toList = true := Eq.refl true

private theorem margin685 : marginCheck 10 (adjData adj685) scaled685.toList = true := Eq.refl true

private def vertices685 : Vector code685.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code685.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code685.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code685.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code685.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code685.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code685.extra 4))⟩]

private def edges685 : List (code685.Vertex × code685.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code685.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code685.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code685.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code685.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code685.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code685.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code685.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code685.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code685.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code685.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code685.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code685.extra 4))⟩, Sum.inl 3)]

private theorem increasing685 : MostafaCompact.increasing (vertices685.toList.map (vertexKey code685)) = true := Eq.refl true

private theorem verticesChecked685 : (letI := codeOrder code685; vertexVector code685.Vertex) = vertices685 :=
  vertexVector_of_increasing code685 vertices685 increasing685

private theorem edgesChecked685 : ((orderedEdges code685) == edges685) = true := Eq.refl true

private theorem adjRaw685 : ((predecessorsFrom code685 vertices685 edges685).toList == adj685.toList) = true := Eq.refl true

private theorem adjChecked685 : (letI := codeOrder code685; indexedPredecessors code685.graph) = adj685 := by
  rw [← predecessorsFrom_eq, verticesChecked685, beq_iff_eq.mp edgesChecked685]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw685)

private theorem serial685 : serialCode code685 = [16, 288, 309, 560, 561] := Eq.refl [16, 288, 309, 560, 561]

private theorem decoded685 : decodeKey 4 [16, 288, 309, 560, 561] = some code685 := by
  rw [← serial685]
  exact decodeKey_serial code685 (by decide) (by decide +kernel)

private def code686 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 1, 0, 4].get⟩

private def adj686 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3, 5], [3, 4, 6], [1, 2], [2, 5, 9], [1, 4], [2, 7], [6, 8], [7, 9], [4, 8]]

private def witness686 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 2), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 2), (4, 2), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled686 : Vector Nat 10 := #v[0, 18, 25, 12, 25, 12, 12, 5, 5, 12]

private theorem bfs686 : bfsCheck 10 (adjData adj686) (witnessData witness686) = true := Eq.refl true

private theorem scores686 : scoresCheck 10 2 (witnessData witness686) scaled686.toList = true := Eq.refl true

private theorem margin686 : marginCheck 10 (adjData adj686) scaled686.toList = true := Eq.refl true

private def vertices686 : Vector code686.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code686.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code686.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code686.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code686.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code686.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code686.extra 4))⟩]

private def edges686 : List (code686.Vertex × code686.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code686.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code686.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code686.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code686.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code686.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code686.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code686.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code686.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code686.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code686.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code686.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code686.extra 4))⟩, Sum.inl 3)]

private theorem increasing686 : MostafaCompact.increasing (vertices686.toList.map (vertexKey code686)) = true := Eq.refl true

private theorem verticesChecked686 : (letI := codeOrder code686; vertexVector code686.Vertex) = vertices686 :=
  vertexVector_of_increasing code686 vertices686 increasing686

private theorem edgesChecked686 : ((orderedEdges code686) == edges686) = true := Eq.refl true

private theorem adjRaw686 : ((predecessorsFrom code686 vertices686 edges686).toList == adj686.toList) = true := Eq.refl true

private theorem adjChecked686 : (letI := codeOrder code686; indexedPredecessors code686.graph) = adj686 := by
  rw [← predecessorsFrom_eq, verticesChecked686, beq_iff_eq.mp edgesChecked686]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw686)

private theorem serial686 : serialCode code686 = [16, 289, 305, 560, 564] := Eq.refl [16, 289, 305, 560, 564]

private theorem decoded686 : decodeKey 4 [16, 289, 305, 560, 564] = some code686 := by
  rw [← serial686]
  exact decodeKey_serial code686 (by decide) (by decide +kernel)

private def code687 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 1, 1, 3].get⟩

private def adj687 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3, 5], [3, 6, 7], [1, 2], [5, 6, 9], [1, 4], [2, 4], [2, 8], [7, 9], [4, 8]]

private def witness687 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 2), (4, 1), (5, 2), (4, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 2), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (1, 1), (1, 1), (2, 1), (3, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (2, 1), (2, 1), (3, 1), (4, 3)], #v[(3, 1), (2, 1), (2, 1), (3, 2), (0, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1), (4, 3), (3, 1), (2, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 2), (4, 3), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (2, 1), (3, 1), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (3, 2), (4, 3), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled687 : Vector Nat 10 := #v[0, 64, 65, 41, 65, 41, 22, 26, 16, 26]

private theorem bfs687 : bfsCheck 10 (adjData adj687) (witnessData witness687) = true := Eq.refl true

private theorem scores687 : scoresCheck 10 6 (witnessData witness687) scaled687.toList = true := Eq.refl true

private theorem margin687 : marginCheck 10 (adjData adj687) scaled687.toList = true := Eq.refl true

private def vertices687 : Vector code687.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code687.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code687.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code687.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code687.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code687.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code687.extra 4))⟩]

private def edges687 : List (code687.Vertex × code687.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code687.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code687.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code687.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code687.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code687.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code687.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code687.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code687.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code687.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code687.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code687.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code687.extra 4))⟩, Sum.inl 3)]

private theorem increasing687 : MostafaCompact.increasing (vertices687.toList.map (vertexKey code687)) = true := Eq.refl true

private theorem verticesChecked687 : (letI := codeOrder code687; vertexVector code687.Vertex) = vertices687 :=
  vertexVector_of_increasing code687 vertices687 increasing687

private theorem edgesChecked687 : ((orderedEdges code687) == edges687) = true := Eq.refl true

private theorem adjRaw687 : ((predecessorsFrom code687 vertices687 edges687).toList == adj687.toList) = true := Eq.refl true

private theorem adjChecked687 : (letI := codeOrder code687; indexedPredecessors code687.graph) = adj687 := by
  rw [← predecessorsFrom_eq, verticesChecked687, beq_iff_eq.mp edgesChecked687]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw687)

private theorem serial687 : serialCode code687 = [16, 289, 305, 561, 563] := Eq.refl [16, 289, 305, 561, 563]

private theorem decoded687 : decodeKey 4 [16, 289, 305, 561, 563] = some code687 := by
  rw [← serial687]
  exact decodeKey_serial code687 (by decide) (by decide +kernel)

private def code688 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 1, 2, 2].get⟩

private def adj688 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3, 5], [3, 6, 8], [1, 2], [5, 7, 9], [1, 4], [2, 7], [4, 6], [2, 9], [4, 8]]

private def witness688 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (4, 1), (4, 1), (4, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (3, 1), (3, 1), (3, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (3, 2), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (3, 1), (2, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 2), (3, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled688 : Vector Nat 10 := #v[0, 22, 20, 14, 20, 14, 6, 6, 6, 6]

private theorem bfs688 : bfsCheck 10 (adjData adj688) (witnessData witness688) = true := Eq.refl true

private theorem scores688 : scoresCheck 10 2 (witnessData witness688) scaled688.toList = true := Eq.refl true

private theorem margin688 : marginCheck 10 (adjData adj688) scaled688.toList = true := Eq.refl true

private def vertices688 : Vector code688.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code688.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code688.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code688.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code688.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code688.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code688.extra 4))⟩]

private def edges688 : List (code688.Vertex × code688.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code688.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code688.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code688.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code688.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code688.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code688.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code688.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code688.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code688.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code688.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code688.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code688.extra 4))⟩, Sum.inl 3)]

private theorem increasing688 : MostafaCompact.increasing (vertices688.toList.map (vertexKey code688)) = true := Eq.refl true

private theorem verticesChecked688 : (letI := codeOrder code688; vertexVector code688.Vertex) = vertices688 :=
  vertexVector_of_increasing code688 vertices688 increasing688

private theorem edgesChecked688 : ((orderedEdges code688) == edges688) = true := Eq.refl true

private theorem adjRaw688 : ((predecessorsFrom code688 vertices688 edges688).toList == adj688.toList) = true := Eq.refl true

private theorem adjChecked688 : (letI := codeOrder code688; indexedPredecessors code688.graph) = adj688 := by
  rw [← predecessorsFrom_eq, verticesChecked688, beq_iff_eq.mp edgesChecked688]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw688)

private theorem serial688 : serialCode code688 = [16, 289, 305, 562, 562] := Eq.refl [16, 289, 305, 562, 562]

private theorem decoded688 : decodeKey 4 [16, 289, 305, 562, 562] = some code688 := by
  rw [← serial688]
  exact decodeKey_serial code688 (by decide) (by decide +kernel)

private def code689 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 2, 0, 3].get⟩

private def adj689 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3, 5], [3, 4, 7], [1, 2], [2, 6, 9], [1, 6], [4, 5], [2, 8], [7, 9], [4, 8]]

private def witness689 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 2), (2, 1), (3, 1), (4, 1), (5, 1), (5, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 2), (1, 1), (2, 1), (3, 1), (4, 1), (4, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (2, 1), (3, 1), (3, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 2), (2, 1), (2, 1), (0, 1), (1, 1), (4, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (3, 2), (1, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled689 : Vector Nat 10 := #v[0, 21, 27, 18, 23, 9, 12, 8, 2, 6]

private theorem bfs689 : bfsCheck 10 (adjData adj689) (witnessData witness689) = true := Eq.refl true

private theorem scores689 : scoresCheck 10 2 (witnessData witness689) scaled689.toList = true := Eq.refl true

private theorem margin689 : marginCheck 10 (adjData adj689) scaled689.toList = true := Eq.refl true

private def vertices689 : Vector code689.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code689.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code689.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code689.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code689.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code689.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code689.extra 4))⟩]

private def edges689 : List (code689.Vertex × code689.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code689.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code689.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code689.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code689.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code689.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code689.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code689.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code689.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code689.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code689.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code689.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code689.extra 4))⟩, Sum.inl 3)]

private theorem increasing689 : MostafaCompact.increasing (vertices689.toList.map (vertexKey code689)) = true := Eq.refl true

private theorem verticesChecked689 : (letI := codeOrder code689; vertexVector code689.Vertex) = vertices689 :=
  vertexVector_of_increasing code689 vertices689 increasing689

private theorem edgesChecked689 : ((orderedEdges code689) == edges689) = true := Eq.refl true

private theorem adjRaw689 : ((predecessorsFrom code689 vertices689 edges689).toList == adj689.toList) = true := Eq.refl true

private theorem adjChecked689 : (letI := codeOrder code689; indexedPredecessors code689.graph) = adj689 := by
  rw [← predecessorsFrom_eq, verticesChecked689, beq_iff_eq.mp edgesChecked689]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw689)

private theorem serial689 : serialCode code689 = [16, 289, 306, 560, 563] := Eq.refl [16, 289, 306, 560, 563]

private theorem decoded689 : decodeKey 4 [16, 289, 306, 560, 563] = some code689 := by
  rw [← serial689]
  exact decodeKey_serial code689 (by decide) (by decide +kernel)

private def code690 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 2, 1, 2].get⟩

private def adj690 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3, 5], [3, 7, 8], [1, 2], [6, 7, 9], [1, 6], [4, 5], [2, 4], [2, 9], [4, 8]]

private def witness690 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (1, 1), (1, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1), (2, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 2), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled690 : Vector Nat 10 := #v[0, 23, 21, 17, 17, 12, 13, 6, 6, 5]

private theorem bfs690 : bfsCheck 10 (adjData adj690) (witnessData witness690) = true := Eq.refl true

private theorem scores690 : scoresCheck 10 2 (witnessData witness690) scaled690.toList = true := Eq.refl true

private theorem margin690 : marginCheck 10 (adjData adj690) scaled690.toList = true := Eq.refl true

private def vertices690 : Vector code690.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code690.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code690.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code690.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code690.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code690.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code690.extra 4))⟩]

private def edges690 : List (code690.Vertex × code690.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code690.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code690.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code690.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code690.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code690.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code690.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code690.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code690.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code690.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code690.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code690.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code690.extra 4))⟩, Sum.inl 3)]

private theorem increasing690 : MostafaCompact.increasing (vertices690.toList.map (vertexKey code690)) = true := Eq.refl true

private theorem verticesChecked690 : (letI := codeOrder code690; vertexVector code690.Vertex) = vertices690 :=
  vertexVector_of_increasing code690 vertices690 increasing690

private theorem edgesChecked690 : ((orderedEdges code690) == edges690) = true := Eq.refl true

private theorem adjRaw690 : ((predecessorsFrom code690 vertices690 edges690).toList == adj690.toList) = true := Eq.refl true

private theorem adjChecked690 : (letI := codeOrder code690; indexedPredecessors code690.graph) = adj690 := by
  rw [← predecessorsFrom_eq, verticesChecked690, beq_iff_eq.mp edgesChecked690]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw690)

private theorem serial690 : serialCode code690 = [16, 289, 306, 561, 562] := Eq.refl [16, 289, 306, 561, 562]

private theorem decoded690 : decodeKey 4 [16, 289, 306, 561, 562] = some code690 := by
  rw [← serial690]
  exact decodeKey_serial code690 (by decide) (by decide +kernel)

private def code691 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 3, 0, 2].get⟩

private def adj691 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3, 5], [3, 4, 8], [1, 2], [2, 7, 9], [1, 6], [5, 7], [4, 6], [2, 9], [4, 8]]

private def witness691 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 2), (4, 1), (4, 2), (3, 2), (0, 1), (1, 1)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled691 : Vector Nat 10 := #v[0, 24, 25, 20, 20, 10, 10, 12, 4, 3]

private theorem bfs691 : bfsCheck 10 (adjData adj691) (witnessData witness691) = true := Eq.refl true

private theorem scores691 : scoresCheck 10 2 (witnessData witness691) scaled691.toList = true := Eq.refl true

private theorem margin691 : marginCheck 10 (adjData adj691) scaled691.toList = true := Eq.refl true

private def vertices691 : Vector code691.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code691.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code691.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code691.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code691.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code691.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code691.extra 4))⟩]

private def edges691 : List (code691.Vertex × code691.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code691.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code691.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code691.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code691.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code691.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code691.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code691.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code691.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code691.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code691.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code691.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code691.extra 4))⟩, Sum.inl 3)]

private theorem increasing691 : MostafaCompact.increasing (vertices691.toList.map (vertexKey code691)) = true := Eq.refl true

private theorem verticesChecked691 : (letI := codeOrder code691; vertexVector code691.Vertex) = vertices691 :=
  vertexVector_of_increasing code691 vertices691 increasing691

private theorem edgesChecked691 : ((orderedEdges code691) == edges691) = true := Eq.refl true

private theorem adjRaw691 : ((predecessorsFrom code691 vertices691 edges691).toList == adj691.toList) = true := Eq.refl true

private theorem adjChecked691 : (letI := codeOrder code691; indexedPredecessors code691.graph) = adj691 := by
  rw [← predecessorsFrom_eq, verticesChecked691, beq_iff_eq.mp edgesChecked691]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw691)

private theorem serial691 : serialCode code691 = [16, 289, 307, 560, 562] := Eq.refl [16, 289, 307, 560, 562]

private theorem decoded691 : decodeKey 4 [16, 289, 307, 560, 562] = some code691 := by
  rw [← serial691]
  exact decodeKey_serial code691 (by decide) (by decide +kernel)

private def code692 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 3, 1, 1].get⟩

private def adj692 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3, 5], [3, 8, 9], [1, 2], [7, 8, 9], [1, 6], [5, 7], [4, 6], [2, 4], [2, 4]]

private def witness692 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 3), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 3), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 2), (3, 1), (4, 3), (3, 2), (1, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (3, 1), (4, 3), (2, 1), (2, 1)], #v[(5, 3), (4, 3), (2, 2), (3, 2), (0, 1), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 2), (4, 2)], #v[(3, 1), (2, 1), (4, 3), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (3, 2), (4, 3), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (0, 1), (2, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (2, 2), (0, 1)]]

private def scaled692 : Vector Nat 10 := #v[0, 76, 63, 58, 47, 38, 36, 38, 17, 17]

private theorem bfs692 : bfsCheck 10 (adjData adj692) (witnessData witness692) = true := Eq.refl true

private theorem scores692 : scoresCheck 10 6 (witnessData witness692) scaled692.toList = true := Eq.refl true

private theorem margin692 : marginCheck 10 (adjData adj692) scaled692.toList = true := Eq.refl true

private def vertices692 : Vector code692.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code692.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code692.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code692.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code692.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code692.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code692.extra 4))⟩]

private def edges692 : List (code692.Vertex × code692.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code692.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code692.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code692.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code692.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code692.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code692.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code692.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code692.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code692.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code692.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code692.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code692.extra 4))⟩, Sum.inl 3)]

private theorem increasing692 : MostafaCompact.increasing (vertices692.toList.map (vertexKey code692)) = true := Eq.refl true

private theorem verticesChecked692 : (letI := codeOrder code692; vertexVector code692.Vertex) = vertices692 :=
  vertexVector_of_increasing code692 vertices692 increasing692

private theorem edgesChecked692 : ((orderedEdges code692) == edges692) = true := Eq.refl true

private theorem adjRaw692 : ((predecessorsFrom code692 vertices692 edges692).toList == adj692.toList) = true := Eq.refl true

private theorem adjChecked692 : (letI := codeOrder code692; indexedPredecessors code692.graph) = adj692 := by
  rw [← predecessorsFrom_eq, verticesChecked692, beq_iff_eq.mp edgesChecked692]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw692)

private theorem serial692 : serialCode code692 = [16, 289, 307, 561, 561] := Eq.refl [16, 289, 307, 561, 561]

private theorem decoded692 : decodeKey 4 [16, 289, 307, 561, 561] = some code692 := by
  rw [← serial692]
  exact decodeKey_serial code692 (by decide) (by decide +kernel)

private def code693 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 4, 0, 1].get⟩

private def adj693 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3, 5], [3, 4, 9], [1, 2], [2, 8, 9], [1, 6], [5, 7], [6, 8], [4, 7], [2, 4]]

private def witness693 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 2), (3, 1), (2, 1), (1, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (4, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(3, 1), (2, 1), (4, 2), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1)], #v[(4, 1), (3, 1), (3, 1), (4, 2), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (0, 1)]]

private def scaled693 : Vector Nat 10 := #v[0, 27, 20, 20, 16, 14, 12, 12, 13, 0]

private theorem bfs693 : bfsCheck 10 (adjData adj693) (witnessData witness693) = true := Eq.refl true

private theorem scores693 : scoresCheck 10 2 (witnessData witness693) scaled693.toList = true := Eq.refl true

private theorem margin693 : marginCheck 10 (adjData adj693) scaled693.toList = true := Eq.refl true

private def vertices693 : Vector code693.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code693.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code693.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code693.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code693.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code693.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code693.extra 4))⟩]

private def edges693 : List (code693.Vertex × code693.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code693.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code693.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code693.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code693.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code693.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code693.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code693.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code693.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code693.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code693.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code693.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code693.extra 4))⟩, Sum.inl 3)]

private theorem increasing693 : MostafaCompact.increasing (vertices693.toList.map (vertexKey code693)) = true := Eq.refl true

private theorem verticesChecked693 : (letI := codeOrder code693; vertexVector code693.Vertex) = vertices693 :=
  vertexVector_of_increasing code693 vertices693 increasing693

private theorem edgesChecked693 : ((orderedEdges code693) == edges693) = true := Eq.refl true

private theorem adjRaw693 : ((predecessorsFrom code693 vertices693 edges693).toList == adj693.toList) = true := Eq.refl true

private theorem adjChecked693 : (letI := codeOrder code693; indexedPredecessors code693.graph) = adj693 := by
  rw [← predecessorsFrom_eq, verticesChecked693, beq_iff_eq.mp edgesChecked693]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw693)

private theorem serial693 : serialCode code693 = [16, 289, 308, 560, 561] := Eq.refl [16, 289, 308, 560, 561]

private theorem decoded693 : decodeKey 4 [16, 289, 308, 560, 561] = some code693 := by
  rw [← serial693]
  exact decodeKey_serial code693 (by decide) (by decide +kernel)

private def code694 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 2, 2, 0, 2].get⟩

private def adj694 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3, 6], [4, 5, 8], [1, 5], [2, 7, 9], [2, 3], [1, 7], [4, 6], [2, 9], [4, 8]]

private def witness694 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 1), (5, 1), (5, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 2)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 2)], #v[(4, 1), (3, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (2, 1), (3, 2)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (3, 1), (1, 1), (3, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 2), (2, 1), (4, 2), (3, 2), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 2), (4, 2), (1, 1), (3, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled694 : Vector Nat 10 := #v[0, 22, 21, 14, 21, 16, 14, 16, 3, 3]

private theorem bfs694 : bfsCheck 10 (adjData adj694) (witnessData witness694) = true := Eq.refl true

private theorem scores694 : scoresCheck 10 2 (witnessData witness694) scaled694.toList = true := Eq.refl true

private theorem margin694 : marginCheck 10 (adjData adj694) scaled694.toList = true := Eq.refl true

private def vertices694 : Vector code694.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code694.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code694.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code694.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code694.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code694.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code694.extra 4))⟩]

private def edges694 : List (code694.Vertex × code694.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code694.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code694.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code694.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code694.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code694.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code694.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code694.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code694.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code694.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code694.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code694.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code694.extra 4))⟩, Sum.inl 3)]

private theorem increasing694 : MostafaCompact.increasing (vertices694.toList.map (vertexKey code694)) = true := Eq.refl true

private theorem verticesChecked694 : (letI := codeOrder code694; vertexVector code694.Vertex) = vertices694 :=
  vertexVector_of_increasing code694 vertices694 increasing694

private theorem edgesChecked694 : ((orderedEdges code694) == edges694) = true := Eq.refl true

private theorem adjRaw694 : ((predecessorsFrom code694 vertices694 edges694).toList == adj694.toList) = true := Eq.refl true

private theorem adjChecked694 : (letI := codeOrder code694; indexedPredecessors code694.graph) = adj694 := by
  rw [← predecessorsFrom_eq, verticesChecked694, beq_iff_eq.mp edgesChecked694]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw694)

private theorem serial694 : serialCode code694 = [16, 290, 306, 560, 562] := Eq.refl [16, 290, 306, 560, 562]

private theorem decoded694 : decodeKey 4 [16, 290, 306, 560, 562] = some code694 := by
  rw [← serial694]
  exact decodeKey_serial code694 (by decide) (by decide +kernel)

private def code695 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 2, 2, 1, 1].get⟩

private def adj695 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3, 6], [5, 8, 9], [1, 5], [7, 8, 9], [2, 3], [1, 7], [4, 6], [2, 4], [2, 4]]

private def witness695 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 1), (5, 2), (5, 2)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (4, 2), (4, 2)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 2), (1, 1), (4, 3), (3, 2), (1, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 3), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 2), (4, 3), (0, 1), (3, 2), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (0, 1), (3, 1), (4, 3), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (4, 3), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 2), (3, 1), (1, 1), (4, 3), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(5, 2), (4, 2), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (0, 1), (2, 2)], #v[(5, 2), (4, 2), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (2, 2), (0, 1)]]

private def scaled695 : Vector Nat 10 := #v[0, 72, 53, 46, 53, 48, 46, 48, 15, 15]

private theorem bfs695 : bfsCheck 10 (adjData adj695) (witnessData witness695) = true := Eq.refl true

private theorem scores695 : scoresCheck 10 6 (witnessData witness695) scaled695.toList = true := Eq.refl true

private theorem margin695 : marginCheck 10 (adjData adj695) scaled695.toList = true := Eq.refl true

private def vertices695 : Vector code695.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code695.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code695.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code695.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code695.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code695.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code695.extra 4))⟩]

private def edges695 : List (code695.Vertex × code695.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code695.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code695.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code695.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code695.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code695.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code695.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code695.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code695.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code695.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code695.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code695.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code695.extra 4))⟩, Sum.inl 3)]

private theorem increasing695 : MostafaCompact.increasing (vertices695.toList.map (vertexKey code695)) = true := Eq.refl true

private theorem verticesChecked695 : (letI := codeOrder code695; vertexVector code695.Vertex) = vertices695 :=
  vertexVector_of_increasing code695 vertices695 increasing695

private theorem edgesChecked695 : ((orderedEdges code695) == edges695) = true := Eq.refl true

private theorem adjRaw695 : ((predecessorsFrom code695 vertices695 edges695).toList == adj695.toList) = true := Eq.refl true

private theorem adjChecked695 : (letI := codeOrder code695; indexedPredecessors code695.graph) = adj695 := by
  rw [← predecessorsFrom_eq, verticesChecked695, beq_iff_eq.mp edgesChecked695]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw695)

private theorem serial695 : serialCode code695 = [16, 290, 306, 561, 561] := Eq.refl [16, 290, 306, 561, 561]

private theorem decoded695 : decodeKey 4 [16, 290, 306, 561, 561] = some code695 := by
  rw [← serial695]
  exact decodeKey_serial code695 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 684).take 12 = [[16, 288, 308, 561, 561], [16, 288, 309, 560, 561], [16, 289, 305, 560, 564], [16, 289, 305, 561, 563], [16, 289, 305, 562, 562], [16, 289, 306, 560, 563], [16, 289, 306, 561, 562], [16, 289, 307, 560, 562], [16, 289, 307, 561, 561], [16, 289, 308, 560, 561], [16, 290, 306, 560, 562], [16, 290, 306, 561, 561]] :=
  Eq.refl [[16, 288, 308, 561, 561], [16, 288, 309, 560, 561], [16, 289, 305, 560, 564], [16, 289, 305, 561, 563], [16, 289, 305, 562, 562], [16, 289, 306, 560, 563], [16, 289, 306, 561, 562], [16, 289, 307, 560, 562], [16, 289, 307, 561, 561], [16, 289, 308, 560, 561], [16, 290, 306, 560, 562], [16, 290, 306, 561, 561]]

theorem slice684 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 684 12 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded684 (MostafaFinal.strict_of_compact code684 adj684 witness684
    scaled684 6 adjChecked684.symm bfs684 scores684 margin684)
  (scoresOn_cons decoded685 (MostafaFinal.strict_of_compact code685 adj685 witness685
    scaled685 2 adjChecked685.symm bfs685 scores685 margin685)
  (scoresOn_cons decoded686 (MostafaFinal.strict_of_compact code686 adj686 witness686
    scaled686 2 adjChecked686.symm bfs686 scores686 margin686)
  (scoresOn_cons decoded687 (MostafaFinal.strict_of_compact code687 adj687 witness687
    scaled687 6 adjChecked687.symm bfs687 scores687 margin687)
  (scoresOn_cons decoded688 (MostafaFinal.strict_of_compact code688 adj688 witness688
    scaled688 2 adjChecked688.symm bfs688 scores688 margin688)
  (scoresOn_cons decoded689 (MostafaFinal.strict_of_compact code689 adj689 witness689
    scaled689 2 adjChecked689.symm bfs689 scores689 margin689)
  (scoresOn_cons decoded690 (MostafaFinal.strict_of_compact code690 adj690 witness690
    scaled690 2 adjChecked690.symm bfs690 scores690 margin690)
  (scoresOn_cons decoded691 (MostafaFinal.strict_of_compact code691 adj691 witness691
    scaled691 2 adjChecked691.symm bfs691 scores691 margin691)
  (scoresOn_cons decoded692 (MostafaFinal.strict_of_compact code692 adj692 witness692
    scaled692 6 adjChecked692.symm bfs692 scores692 margin692)
  (scoresOn_cons decoded693 (MostafaFinal.strict_of_compact code693 adj693 witness693
    scaled693 2 adjChecked693.symm bfs693 scores693 margin693)
  (scoresOn_cons decoded694 (MostafaFinal.strict_of_compact code694 adj694 witness694
    scaled694 2 adjChecked694.symm bfs694 scores694 margin694)
  (scoresOn_cons decoded695 (MostafaFinal.strict_of_compact code695 adj695 witness695
    scaled695 6 adjChecked695.symm bfs695 scores695 margin695)
  (scoresOn_nil 4)))))))))))))

end Orbit4At684N12Extra
