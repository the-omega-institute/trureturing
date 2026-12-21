/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From0600/Orbit4At768N12Extra
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 768 through 779. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At768N12Extra

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code768 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 2, 3, 1, 1].get⟩

private def adj768 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3, 6], [5, 9, 10], [1, 5], [8, 9, 10], [2, 3], [1, 7], [6, 8], [4, 7], [2, 4], [2, 4]]

private def witness768 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 2), (1, 1), (4, 1), (4, 2), (3, 2), (1, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 2), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 2), (4, 2), (0, 1), (3, 2), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (0, 1), (3, 1), (4, 1), (4, 2), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (4, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (4, 1)], #v[(3, 1), (2, 1), (4, 2), (3, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (3, 2), (4, 1), (1, 1), (4, 2), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (4, 1), (3, 1), (2, 1), (0, 1), (2, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (4, 1), (3, 1), (2, 1), (2, 2), (0, 1)]]

private def scaled768 : Vector Nat 11 := #v[0, 30, 23, 22, 19, 22, 18, 18, 18, 6, 6]

private theorem bfs768 : bfsCheck 11 (adjData adj768) (witnessData witness768) = true := Eq.refl true

private theorem scores768 : scoresCheck 11 2 (witnessData witness768) scaled768.toList = true := Eq.refl true

private theorem margin768 : marginCheck 11 (adjData adj768) scaled768.toList = true := Eq.refl true

private def vertices768 : Vector code768.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code768.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code768.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code768.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code768.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code768.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code768.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code768.extra 4))⟩]

private def edges768 : List (code768.Vertex × code768.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code768.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code768.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code768.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code768.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code768.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code768.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code768.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code768.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code768.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code768.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code768.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code768.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code768.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code768.extra 4))⟩, Sum.inl 3)]

private theorem increasing768 : MostafaCompact.increasing (vertices768.toList.map (vertexKey code768)) = true := Eq.refl true

private theorem verticesChecked768 : (letI := codeOrder code768; vertexVector code768.Vertex) = vertices768 :=
  vertexVector_of_increasing code768 vertices768 increasing768

private theorem edgesChecked768 : ((orderedEdges code768) == edges768) = true := Eq.refl true

private theorem adjRaw768 : ((predecessorsFrom code768 vertices768 edges768).toList == adj768.toList) = true := Eq.refl true

private theorem adjChecked768 : (letI := codeOrder code768; indexedPredecessors code768.graph) = adj768 := by
  rw [← predecessorsFrom_eq, verticesChecked768, beq_iff_eq.mp edgesChecked768]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw768)

private theorem serial768 : serialCode code768 = [16, 290, 307, 561, 561] := Eq.refl [16, 290, 307, 561, 561]

private theorem decoded768 : decodeKey 4 [16, 290, 307, 561, 561] = some code768 := by
  rw [← serial768]
  exact decodeKey_serial code768 (by decide) (by decide +kernel)

private def code769 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 2, 4, 0, 1].get⟩

private def adj769 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3, 6], [4, 5, 10], [1, 5], [2, 9, 10], [2, 3], [1, 7], [6, 8], [7, 9], [4, 8], [2, 4]]

private def witness769 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (4, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 2)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1)], #v[(4, 1), (3, 1), (3, 1), (4, 1), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (5, 2), (4, 1), (3, 1), (2, 1), (0, 1)]]

private def scaled769 : Vector Nat 11 := #v[0, 31, 23, 23, 19, 23, 18, 17, 17, 17, 0]

private theorem bfs769 : bfsCheck 11 (adjData adj769) (witnessData witness769) = true := Eq.refl true

private theorem scores769 : scoresCheck 11 2 (witnessData witness769) scaled769.toList = true := Eq.refl true

private theorem margin769 : marginCheck 11 (adjData adj769) scaled769.toList = true := Eq.refl true

private def vertices769 : Vector code769.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code769.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code769.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code769.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code769.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code769.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code769.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code769.extra 4))⟩]

private def edges769 : List (code769.Vertex × code769.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code769.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code769.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code769.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code769.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code769.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code769.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code769.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code769.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code769.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code769.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code769.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code769.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code769.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code769.extra 4))⟩, Sum.inl 3)]

private theorem increasing769 : MostafaCompact.increasing (vertices769.toList.map (vertexKey code769)) = true := Eq.refl true

private theorem verticesChecked769 : (letI := codeOrder code769; vertexVector code769.Vertex) = vertices769 :=
  vertexVector_of_increasing code769 vertices769 increasing769

private theorem edgesChecked769 : ((orderedEdges code769) == edges769) = true := Eq.refl true

private theorem adjRaw769 : ((predecessorsFrom code769 vertices769 edges769).toList == adj769.toList) = true := Eq.refl true

private theorem adjChecked769 : (letI := codeOrder code769; indexedPredecessors code769.graph) = adj769 := by
  rw [← predecessorsFrom_eq, verticesChecked769, beq_iff_eq.mp edgesChecked769]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw769)

private theorem serial769 : serialCode code769 = [16, 290, 308, 560, 561] := Eq.refl [16, 290, 308, 560, 561]

private theorem decoded769 : decodeKey 4 [16, 290, 308, 560, 561] = some code769 := by
  rw [← serial769]
  exact decodeKey_serial code769 (by decide) (by decide +kernel)

private def code770 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 3, 3, 0, 1].get⟩

private def adj770 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3, 7], [4, 6, 10], [1, 5], [2, 9, 10], [3, 6], [2, 5], [1, 8], [7, 9], [4, 8], [2, 4]]

private def witness770 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (6, 2)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (5, 2)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (4, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1)], #v[(6, 2), (5, 2), (1, 1), (4, 1), (1, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (0, 1)]]

private def scaled770 : Vector Nat 11 := #v[0, 30, 20, 20, 20, 20, 20, 20, 20, 20, 0]

private theorem bfs770 : bfsCheck 11 (adjData adj770) (witnessData witness770) = true := Eq.refl true

private theorem scores770 : scoresCheck 11 2 (witnessData witness770) scaled770.toList = true := Eq.refl true

private theorem margin770 : marginCheck 11 (adjData adj770) scaled770.toList = true := Eq.refl true

private def vertices770 : Vector code770.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code770.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code770.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code770.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code770.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code770.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code770.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code770.extra 4))⟩]

private def edges770 : List (code770.Vertex × code770.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code770.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code770.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code770.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code770.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code770.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code770.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code770.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code770.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code770.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code770.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code770.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code770.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code770.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code770.extra 4))⟩, Sum.inl 3)]

private theorem increasing770 : MostafaCompact.increasing (vertices770.toList.map (vertexKey code770)) = true := Eq.refl true

private theorem verticesChecked770 : (letI := codeOrder code770; vertexVector code770.Vertex) = vertices770 :=
  vertexVector_of_increasing code770 vertices770 increasing770

private theorem edgesChecked770 : ((orderedEdges code770) == edges770) = true := Eq.refl true

private theorem adjRaw770 : ((predecessorsFrom code770 vertices770 edges770).toList == adj770.toList) = true := Eq.refl true

private theorem adjChecked770 : (letI := codeOrder code770; indexedPredecessors code770.graph) = adj770 := by
  rw [← predecessorsFrom_eq, verticesChecked770, beq_iff_eq.mp edgesChecked770]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw770)

private theorem serial770 : serialCode code770 = [16, 291, 307, 560, 561] := Eq.refl [16, 291, 307, 560, 561]

private theorem decoded770 : decodeKey 4 [16, 291, 307, 560, 561] = some code770 := by
  rw [← serial770]
  exact decodeKey_serial code770 (by decide) (by decide +kernel)

private def code771 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 0, 0, 6].get⟩

private def adj771 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2], [1, 3, 4], [2, 4, 5], [2, 3, 10], [3, 6], [5, 7], [6, 8], [7, 9], [8, 10], [4, 9]]

private def witness771 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (4, 2), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled771 : Vector Nat 11 := #v[0, 18, 32, 27, 27, 21, 15, 9, 9, 15, 21]

private theorem bfs771 : bfsCheck 11 (adjData adj771) (witnessData witness771) = true := Eq.refl true

private theorem scores771 : scoresCheck 11 2 (witnessData witness771) scaled771.toList = true := Eq.refl true

private theorem margin771 : marginCheck 11 (adjData adj771) scaled771.toList = true := Eq.refl true

private def vertices771 : Vector code771.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code771.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code771.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code771.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code771.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code771.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code771.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code771.extra 4))⟩]

private def edges771 : List (code771.Vertex × code771.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code771.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code771.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code771.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code771.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code771.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code771.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code771.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code771.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code771.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code771.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code771.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code771.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code771.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code771.extra 4))⟩, Sum.inl 3)]

private theorem increasing771 : MostafaCompact.increasing (vertices771.toList.map (vertexKey code771)) = true := Eq.refl true

private theorem verticesChecked771 : (letI := codeOrder code771; vertexVector code771.Vertex) = vertices771 :=
  vertexVector_of_increasing code771 vertices771 increasing771

private theorem edgesChecked771 : ((orderedEdges code771) == edges771) = true := Eq.refl true

private theorem adjRaw771 : ((predecessorsFrom code771 vertices771 edges771).toList == adj771.toList) = true := Eq.refl true

private theorem adjChecked771 : (letI := codeOrder code771; indexedPredecessors code771.graph) = adj771 := by
  rw [← predecessorsFrom_eq, verticesChecked771, beq_iff_eq.mp edgesChecked771]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw771)

private theorem serial771 : serialCode code771 = [17, 288, 304, 560, 566] := Eq.refl [17, 288, 304, 560, 566]

private theorem decoded771 : decodeKey 4 [17, 288, 304, 560, 566] = some code771 := by
  rw [← serial771]
  exact decodeKey_serial code771 (by decide) (by decide +kernel)

private def code772 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 0, 1, 5].get⟩

private def adj772 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2], [1, 3, 4], [2, 5, 6], [2, 5, 10], [3, 4], [3, 7], [6, 8], [7, 9], [8, 10], [4, 9]]

private def witness772 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 2), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 2), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 2), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 2), (1, 1), (1, 1), (2, 1), (3, 1), (4, 3), (3, 2)], #v[(3, 1), (2, 1), (1, 1), (2, 2), (0, 1), (1, 1), (3, 2), (4, 3), (3, 1), (2, 1), (1, 1)], #v[(4, 2), (3, 2), (2, 2), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 3)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 3), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 2), (5, 2), (4, 2), (3, 1), (3, 1), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 3), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 2), (1, 1), (2, 1), (4, 3), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled772 : Vector Nat 11 := #v[0, 54, 111, 83, 83, 15, 54, 34, 24, 34, 54]

private theorem bfs772 : bfsCheck 11 (adjData adj772) (witnessData witness772) = true := Eq.refl true

private theorem scores772 : scoresCheck 11 6 (witnessData witness772) scaled772.toList = true := Eq.refl true

private theorem margin772 : marginCheck 11 (adjData adj772) scaled772.toList = true := Eq.refl true

private def vertices772 : Vector code772.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code772.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code772.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code772.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code772.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code772.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code772.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code772.extra 4))⟩]

private def edges772 : List (code772.Vertex × code772.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code772.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code772.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code772.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code772.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code772.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code772.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code772.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code772.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code772.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code772.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code772.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code772.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code772.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code772.extra 4))⟩, Sum.inl 3)]

private theorem increasing772 : MostafaCompact.increasing (vertices772.toList.map (vertexKey code772)) = true := Eq.refl true

private theorem verticesChecked772 : (letI := codeOrder code772; vertexVector code772.Vertex) = vertices772 :=
  vertexVector_of_increasing code772 vertices772 increasing772

private theorem edgesChecked772 : ((orderedEdges code772) == edges772) = true := Eq.refl true

private theorem adjRaw772 : ((predecessorsFrom code772 vertices772 edges772).toList == adj772.toList) = true := Eq.refl true

private theorem adjChecked772 : (letI := codeOrder code772; indexedPredecessors code772.graph) = adj772 := by
  rw [← predecessorsFrom_eq, verticesChecked772, beq_iff_eq.mp edgesChecked772]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw772)

private theorem serial772 : serialCode code772 = [17, 288, 304, 561, 565] := Eq.refl [17, 288, 304, 561, 565]

private theorem decoded772 : decodeKey 4 [17, 288, 304, 561, 565] = some code772 := by
  rw [← serial772]
  exact decodeKey_serial code772 (by decide) (by decide +kernel)

private def code773 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 0, 2, 4].get⟩

private def adj773 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2], [1, 3, 4], [2, 5, 7], [2, 6, 10], [3, 6], [4, 5], [3, 8], [7, 9], [8, 10], [4, 9]]

private def witness773 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled773 : Vector Nat 11 := #v[0, 18, 38, 28, 28, 5, 5, 14, 7, 7, 14]

private theorem bfs773 : bfsCheck 11 (adjData adj773) (witnessData witness773) = true := Eq.refl true

private theorem scores773 : scoresCheck 11 2 (witnessData witness773) scaled773.toList = true := Eq.refl true

private theorem margin773 : marginCheck 11 (adjData adj773) scaled773.toList = true := Eq.refl true

private def vertices773 : Vector code773.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code773.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code773.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code773.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code773.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code773.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code773.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code773.extra 4))⟩]

private def edges773 : List (code773.Vertex × code773.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code773.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code773.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code773.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code773.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code773.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code773.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code773.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code773.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code773.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code773.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code773.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code773.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code773.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code773.extra 4))⟩, Sum.inl 3)]

private theorem increasing773 : MostafaCompact.increasing (vertices773.toList.map (vertexKey code773)) = true := Eq.refl true

private theorem verticesChecked773 : (letI := codeOrder code773; vertexVector code773.Vertex) = vertices773 :=
  vertexVector_of_increasing code773 vertices773 increasing773

private theorem edgesChecked773 : ((orderedEdges code773) == edges773) = true := Eq.refl true

private theorem adjRaw773 : ((predecessorsFrom code773 vertices773 edges773).toList == adj773.toList) = true := Eq.refl true

private theorem adjChecked773 : (letI := codeOrder code773; indexedPredecessors code773.graph) = adj773 := by
  rw [← predecessorsFrom_eq, verticesChecked773, beq_iff_eq.mp edgesChecked773]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw773)

private theorem serial773 : serialCode code773 = [17, 288, 304, 562, 564] := Eq.refl [17, 288, 304, 562, 564]

private theorem decoded773 : decodeKey 4 [17, 288, 304, 562, 564] = some code773 := by
  rw [← serial773]
  exact decodeKey_serial code773 (by decide) (by decide +kernel)

private def code774 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 0, 3, 3].get⟩

private def adj774 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2], [1, 3, 4], [2, 5, 8], [2, 7, 10], [3, 6], [5, 7], [4, 6], [3, 9], [8, 10], [4, 9]]

private def witness774 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 2), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 2), (1, 1), (2, 1), (3, 2)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 2), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 2), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 3)], #v[(5, 2), (4, 2), (3, 2), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 2), (1, 1), (2, 1), (1, 1), (0, 1), (4, 3), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (3, 1), (4, 3), (0, 1), (1, 1), (2, 1)], #v[(5, 2), (4, 2), (3, 2), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 2), (1, 1), (4, 3), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled774 : Vector Nat 11 := #v[0, 54, 118, 89, 89, 29, 16, 29, 29, 16, 29]

private theorem bfs774 : bfsCheck 11 (adjData adj774) (witnessData witness774) = true := Eq.refl true

private theorem scores774 : scoresCheck 11 6 (witnessData witness774) scaled774.toList = true := Eq.refl true

private theorem margin774 : marginCheck 11 (adjData adj774) scaled774.toList = true := Eq.refl true

private def vertices774 : Vector code774.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code774.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code774.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code774.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code774.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code774.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code774.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code774.extra 4))⟩]

private def edges774 : List (code774.Vertex × code774.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code774.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code774.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code774.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code774.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code774.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code774.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code774.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code774.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code774.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code774.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code774.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code774.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code774.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code774.extra 4))⟩, Sum.inl 3)]

private theorem increasing774 : MostafaCompact.increasing (vertices774.toList.map (vertexKey code774)) = true := Eq.refl true

private theorem verticesChecked774 : (letI := codeOrder code774; vertexVector code774.Vertex) = vertices774 :=
  vertexVector_of_increasing code774 vertices774 increasing774

private theorem edgesChecked774 : ((orderedEdges code774) == edges774) = true := Eq.refl true

private theorem adjRaw774 : ((predecessorsFrom code774 vertices774 edges774).toList == adj774.toList) = true := Eq.refl true

private theorem adjChecked774 : (letI := codeOrder code774; indexedPredecessors code774.graph) = adj774 := by
  rw [← predecessorsFrom_eq, verticesChecked774, beq_iff_eq.mp edgesChecked774]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw774)

private theorem serial774 : serialCode code774 = [17, 288, 304, 563, 563] := Eq.refl [17, 288, 304, 563, 563]

private theorem decoded774 : decodeKey 4 [17, 288, 304, 563, 563] = some code774 := by
  rw [← serial774]
  exact decodeKey_serial code774 (by decide) (by decide +kernel)

private def code775 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 1, 0, 5].get⟩

private def adj775 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2], [1, 3, 5], [2, 4, 6], [3, 5, 10], [2, 4], [3, 7], [6, 8], [7, 9], [8, 10], [4, 9]]

private def witness775 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (6, 1), (6, 2), (5, 2)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 1), (5, 2), (4, 2)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (4, 1), (4, 2), (3, 2)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 2), (3, 2), (2, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 2), (1, 1), (0, 1), (3, 2), (4, 2), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (3, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 2), (5, 2), (4, 2), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 2), (4, 2), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled775 : Vector Nat 11 := #v[0, 18, 35, 37, 27, 9, 20, 12, 6, 8, 16]

private theorem bfs775 : bfsCheck 11 (adjData adj775) (witnessData witness775) = true := Eq.refl true

private theorem scores775 : scoresCheck 11 2 (witnessData witness775) scaled775.toList = true := Eq.refl true

private theorem margin775 : marginCheck 11 (adjData adj775) scaled775.toList = true := Eq.refl true

private def vertices775 : Vector code775.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code775.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code775.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code775.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code775.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code775.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code775.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code775.extra 4))⟩]

private def edges775 : List (code775.Vertex × code775.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code775.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code775.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code775.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code775.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code775.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code775.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code775.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code775.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code775.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code775.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code775.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code775.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code775.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code775.extra 4))⟩, Sum.inl 3)]

private theorem increasing775 : MostafaCompact.increasing (vertices775.toList.map (vertexKey code775)) = true := Eq.refl true

private theorem verticesChecked775 : (letI := codeOrder code775; vertexVector code775.Vertex) = vertices775 :=
  vertexVector_of_increasing code775 vertices775 increasing775

private theorem edgesChecked775 : ((orderedEdges code775) == edges775) = true := Eq.refl true

private theorem adjRaw775 : ((predecessorsFrom code775 vertices775 edges775).toList == adj775.toList) = true := Eq.refl true

private theorem adjChecked775 : (letI := codeOrder code775; indexedPredecessors code775.graph) = adj775 := by
  rw [← predecessorsFrom_eq, verticesChecked775, beq_iff_eq.mp edgesChecked775]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw775)

private theorem serial775 : serialCode code775 = [17, 288, 305, 560, 565] := Eq.refl [17, 288, 305, 560, 565]

private theorem decoded775 : decodeKey 4 [17, 288, 305, 560, 565] = some code775 := by
  rw [← serial775]
  exact decodeKey_serial code775 (by decide) (by decide +kernel)

private def code776 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 1, 1, 4].get⟩

private def adj776 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2], [1, 3, 5], [2, 6, 7], [5, 6, 10], [2, 4], [3, 4], [3, 8], [7, 9], [8, 10], [4, 9]]

private def witness776 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 2), (5, 2), (4, 2), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled776 : Vector Nat 11 := #v[0, 18, 37, 30, 22, 15, 6, 16, 9, 7, 12]

private theorem bfs776 : bfsCheck 11 (adjData adj776) (witnessData witness776) = true := Eq.refl true

private theorem scores776 : scoresCheck 11 2 (witnessData witness776) scaled776.toList = true := Eq.refl true

private theorem margin776 : marginCheck 11 (adjData adj776) scaled776.toList = true := Eq.refl true

private def vertices776 : Vector code776.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code776.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code776.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code776.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code776.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code776.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code776.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code776.extra 4))⟩]

private def edges776 : List (code776.Vertex × code776.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code776.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code776.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code776.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code776.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code776.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code776.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code776.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code776.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code776.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code776.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code776.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code776.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code776.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code776.extra 4))⟩, Sum.inl 3)]

private theorem increasing776 : MostafaCompact.increasing (vertices776.toList.map (vertexKey code776)) = true := Eq.refl true

private theorem verticesChecked776 : (letI := codeOrder code776; vertexVector code776.Vertex) = vertices776 :=
  vertexVector_of_increasing code776 vertices776 increasing776

private theorem edgesChecked776 : ((orderedEdges code776) == edges776) = true := Eq.refl true

private theorem adjRaw776 : ((predecessorsFrom code776 vertices776 edges776).toList == adj776.toList) = true := Eq.refl true

private theorem adjChecked776 : (letI := codeOrder code776; indexedPredecessors code776.graph) = adj776 := by
  rw [← predecessorsFrom_eq, verticesChecked776, beq_iff_eq.mp edgesChecked776]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw776)

private theorem serial776 : serialCode code776 = [17, 288, 305, 561, 564] := Eq.refl [17, 288, 305, 561, 564]

private theorem decoded776 : decodeKey 4 [17, 288, 305, 561, 564] = some code776 := by
  rw [← serial776]
  exact decodeKey_serial code776 (by decide) (by decide +kernel)

private def code777 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 1, 2, 3].get⟩

private def adj777 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2], [1, 3, 5], [2, 6, 8], [5, 7, 10], [2, 4], [3, 7], [4, 6], [3, 9], [8, 10], [4, 9]]

private def witness777 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(5, 2), (4, 2), (3, 2), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled777 : Vector Nat 11 := #v[0, 18, 38, 30, 22, 16, 8, 6, 12, 6, 8]

private theorem bfs777 : bfsCheck 11 (adjData adj777) (witnessData witness777) = true := Eq.refl true

private theorem scores777 : scoresCheck 11 2 (witnessData witness777) scaled777.toList = true := Eq.refl true

private theorem margin777 : marginCheck 11 (adjData adj777) scaled777.toList = true := Eq.refl true

private def vertices777 : Vector code777.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code777.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code777.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code777.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code777.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code777.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code777.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code777.extra 4))⟩]

private def edges777 : List (code777.Vertex × code777.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code777.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code777.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code777.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code777.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code777.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code777.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code777.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code777.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code777.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code777.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code777.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code777.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code777.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code777.extra 4))⟩, Sum.inl 3)]

private theorem increasing777 : MostafaCompact.increasing (vertices777.toList.map (vertexKey code777)) = true := Eq.refl true

private theorem verticesChecked777 : (letI := codeOrder code777; vertexVector code777.Vertex) = vertices777 :=
  vertexVector_of_increasing code777 vertices777 increasing777

private theorem edgesChecked777 : ((orderedEdges code777) == edges777) = true := Eq.refl true

private theorem adjRaw777 : ((predecessorsFrom code777 vertices777 edges777).toList == adj777.toList) = true := Eq.refl true

private theorem adjChecked777 : (letI := codeOrder code777; indexedPredecessors code777.graph) = adj777 := by
  rw [← predecessorsFrom_eq, verticesChecked777, beq_iff_eq.mp edgesChecked777]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw777)

private theorem serial777 : serialCode code777 = [17, 288, 305, 562, 563] := Eq.refl [17, 288, 305, 562, 563]

private theorem decoded777 : decodeKey 4 [17, 288, 305, 562, 563] = some code777 := by
  rw [← serial777]
  exact decodeKey_serial code777 (by decide) (by decide +kernel)

private def code778 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 2, 0, 4].get⟩

private def adj778 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2], [1, 3, 5], [2, 4, 7], [3, 6, 10], [2, 6], [4, 5], [3, 8], [7, 9], [8, 10], [4, 9]]

private def witness778 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 2), (4, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 2), (5, 2), (4, 2), (3, 2), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled778 : Vector Nat 11 := #v[0, 18, 38, 41, 27, 6, 6, 16, 7, 5, 12]

private theorem bfs778 : bfsCheck 11 (adjData adj778) (witnessData witness778) = true := Eq.refl true

private theorem scores778 : scoresCheck 11 2 (witnessData witness778) scaled778.toList = true := Eq.refl true

private theorem margin778 : marginCheck 11 (adjData adj778) scaled778.toList = true := Eq.refl true

private def vertices778 : Vector code778.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code778.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code778.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code778.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code778.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code778.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code778.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code778.extra 4))⟩]

private def edges778 : List (code778.Vertex × code778.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code778.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code778.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code778.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code778.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code778.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code778.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code778.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code778.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code778.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code778.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code778.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code778.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code778.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code778.extra 4))⟩, Sum.inl 3)]

private theorem increasing778 : MostafaCompact.increasing (vertices778.toList.map (vertexKey code778)) = true := Eq.refl true

private theorem verticesChecked778 : (letI := codeOrder code778; vertexVector code778.Vertex) = vertices778 :=
  vertexVector_of_increasing code778 vertices778 increasing778

private theorem edgesChecked778 : ((orderedEdges code778) == edges778) = true := Eq.refl true

private theorem adjRaw778 : ((predecessorsFrom code778 vertices778 edges778).toList == adj778.toList) = true := Eq.refl true

private theorem adjChecked778 : (letI := codeOrder code778; indexedPredecessors code778.graph) = adj778 := by
  rw [← predecessorsFrom_eq, verticesChecked778, beq_iff_eq.mp edgesChecked778]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw778)

private theorem serial778 : serialCode code778 = [17, 288, 306, 560, 564] := Eq.refl [17, 288, 306, 560, 564]

private theorem decoded778 : decodeKey 4 [17, 288, 306, 560, 564] = some code778 := by
  rw [← serial778]
  exact decodeKey_serial code778 (by decide) (by decide +kernel)

private def code779 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 2, 1, 3].get⟩

private def adj779 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2], [1, 3, 5], [2, 7, 8], [6, 7, 10], [2, 6], [4, 5], [3, 4], [3, 9], [8, 10], [4, 9]]

private def witness779 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (5, 2), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1), (6, 3)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (4, 2), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 3)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (3, 2), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 3)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (1, 1), (1, 1), (2, 1), (3, 2)], #v[(5, 2), (4, 2), (3, 2), (2, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 2), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 2), (1, 1), (1, 1), (0, 1), (2, 1), (4, 3), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 2), (3, 1), (4, 3), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (4, 2), (3, 1), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 3), (5, 3), (4, 3), (3, 2), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled779 : Vector Nat 11 := #v[0, 54, 119, 103, 61, 38, 33, 32, 39, 20, 23]

private theorem bfs779 : bfsCheck 11 (adjData adj779) (witnessData witness779) = true := Eq.refl true

private theorem scores779 : scoresCheck 11 6 (witnessData witness779) scaled779.toList = true := Eq.refl true

private theorem margin779 : marginCheck 11 (adjData adj779) scaled779.toList = true := Eq.refl true

private def vertices779 : Vector code779.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code779.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code779.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code779.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code779.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code779.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code779.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code779.extra 4))⟩]

private def edges779 : List (code779.Vertex × code779.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code779.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code779.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code779.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code779.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code779.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code779.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code779.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code779.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code779.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code779.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code779.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code779.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code779.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code779.extra 4))⟩, Sum.inl 3)]

private theorem increasing779 : MostafaCompact.increasing (vertices779.toList.map (vertexKey code779)) = true := Eq.refl true

private theorem verticesChecked779 : (letI := codeOrder code779; vertexVector code779.Vertex) = vertices779 :=
  vertexVector_of_increasing code779 vertices779 increasing779

private theorem edgesChecked779 : ((orderedEdges code779) == edges779) = true := Eq.refl true

private theorem adjRaw779 : ((predecessorsFrom code779 vertices779 edges779).toList == adj779.toList) = true := Eq.refl true

private theorem adjChecked779 : (letI := codeOrder code779; indexedPredecessors code779.graph) = adj779 := by
  rw [← predecessorsFrom_eq, verticesChecked779, beq_iff_eq.mp edgesChecked779]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw779)

private theorem serial779 : serialCode code779 = [17, 288, 306, 561, 563] := Eq.refl [17, 288, 306, 561, 563]

private theorem decoded779 : decodeKey 4 [17, 288, 306, 561, 563] = some code779 := by
  rw [← serial779]
  exact decodeKey_serial code779 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 768).take 12 = [[16, 290, 307, 561, 561], [16, 290, 308, 560, 561], [16, 291, 307, 560, 561], [17, 288, 304, 560, 566], [17, 288, 304, 561, 565], [17, 288, 304, 562, 564], [17, 288, 304, 563, 563], [17, 288, 305, 560, 565], [17, 288, 305, 561, 564], [17, 288, 305, 562, 563], [17, 288, 306, 560, 564], [17, 288, 306, 561, 563]] :=
  Eq.refl [[16, 290, 307, 561, 561], [16, 290, 308, 560, 561], [16, 291, 307, 560, 561], [17, 288, 304, 560, 566], [17, 288, 304, 561, 565], [17, 288, 304, 562, 564], [17, 288, 304, 563, 563], [17, 288, 305, 560, 565], [17, 288, 305, 561, 564], [17, 288, 305, 562, 563], [17, 288, 306, 560, 564], [17, 288, 306, 561, 563]]

theorem slice768 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 768 12 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded768 (MostafaFinal.strict_of_compact code768 adj768 witness768
    scaled768 2 adjChecked768.symm bfs768 scores768 margin768)
  (scoresOn_cons decoded769 (MostafaFinal.strict_of_compact code769 adj769 witness769
    scaled769 2 adjChecked769.symm bfs769 scores769 margin769)
  (scoresOn_cons decoded770 (MostafaFinal.strict_of_compact code770 adj770 witness770
    scaled770 2 adjChecked770.symm bfs770 scores770 margin770)
  (scoresOn_cons decoded771 (MostafaFinal.strict_of_compact code771 adj771 witness771
    scaled771 2 adjChecked771.symm bfs771 scores771 margin771)
  (scoresOn_cons decoded772 (MostafaFinal.strict_of_compact code772 adj772 witness772
    scaled772 6 adjChecked772.symm bfs772 scores772 margin772)
  (scoresOn_cons decoded773 (MostafaFinal.strict_of_compact code773 adj773 witness773
    scaled773 2 adjChecked773.symm bfs773 scores773 margin773)
  (scoresOn_cons decoded774 (MostafaFinal.strict_of_compact code774 adj774 witness774
    scaled774 6 adjChecked774.symm bfs774 scores774 margin774)
  (scoresOn_cons decoded775 (MostafaFinal.strict_of_compact code775 adj775 witness775
    scaled775 2 adjChecked775.symm bfs775 scores775 margin775)
  (scoresOn_cons decoded776 (MostafaFinal.strict_of_compact code776 adj776 witness776
    scaled776 2 adjChecked776.symm bfs776 scores776 margin776)
  (scoresOn_cons decoded777 (MostafaFinal.strict_of_compact code777 adj777 witness777
    scaled777 2 adjChecked777.symm bfs777 scores777 margin777)
  (scoresOn_cons decoded778 (MostafaFinal.strict_of_compact code778 adj778 witness778
    scaled778 2 adjChecked778.symm bfs778 scores778 margin778)
  (scoresOn_cons decoded779 (MostafaFinal.strict_of_compact code779 adj779 witness779
    scaled779 6 adjChecked779.symm bfs779 scores779 margin779)
  (scoresOn_nil 4)))))))))))))

end Orbit4At768N12Extra
