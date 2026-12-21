/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From0600/Orbit4At780N12Extra
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 780 through 791. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At780N12Extra

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code780 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 2, 2, 2].get⟩

private def adj780 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2], [1, 3, 5], [2, 7, 9], [6, 8, 10], [2, 6], [4, 5], [3, 8], [4, 7], [3, 10], [4, 9]]

private def witness780 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (3, 1), (4, 1), (4, 1), (5, 1), (4, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 2), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled780 : Vector Nat 11 := #v[0, 18, 40, 32, 16, 14, 12, 10, 6, 10, 6]

private theorem bfs780 : bfsCheck 11 (adjData adj780) (witnessData witness780) = true := Eq.refl true

private theorem scores780 : scoresCheck 11 2 (witnessData witness780) scaled780.toList = true := Eq.refl true

private theorem margin780 : marginCheck 11 (adjData adj780) scaled780.toList = true := Eq.refl true

private def vertices780 : Vector code780.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code780.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code780.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code780.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code780.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code780.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code780.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code780.extra 4))⟩]

private def edges780 : List (code780.Vertex × code780.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code780.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code780.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code780.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code780.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code780.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code780.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code780.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code780.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code780.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code780.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code780.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code780.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code780.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code780.extra 4))⟩, Sum.inl 3)]

private theorem increasing780 : MostafaCompact.increasing (vertices780.toList.map (vertexKey code780)) = true := Eq.refl true

private theorem verticesChecked780 : (letI := codeOrder code780; vertexVector code780.Vertex) = vertices780 :=
  vertexVector_of_increasing code780 vertices780 increasing780

private theorem edgesChecked780 : ((orderedEdges code780) == edges780) = true := Eq.refl true

private theorem adjRaw780 : ((predecessorsFrom code780 vertices780 edges780).toList == adj780.toList) = true := Eq.refl true

private theorem adjChecked780 : (letI := codeOrder code780; indexedPredecessors code780.graph) = adj780 := by
  rw [← predecessorsFrom_eq, verticesChecked780, beq_iff_eq.mp edgesChecked780]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw780)

private theorem serial780 : serialCode code780 = [17, 288, 306, 562, 562] := Eq.refl [17, 288, 306, 562, 562]

private theorem decoded780 : decodeKey 4 [17, 288, 306, 562, 562] = some code780 := by
  rw [← serial780]
  exact decodeKey_serial code780 (by decide) (by decide +kernel)

private def code781 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 3, 0, 3].get⟩

private def adj781 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2], [1, 3, 5], [2, 4, 8], [3, 7, 10], [2, 6], [5, 7], [4, 6], [3, 9], [8, 10], [4, 9]]

private def witness781 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 2)], #v[(4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1), (4, 2), (4, 1), (3, 1)], #v[(5, 2), (4, 2), (3, 2), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled781 : Vector Nat 11 := #v[0, 18, 42, 39, 27, 11, 7, 10, 10, 2, 6]

private theorem bfs781 : bfsCheck 11 (adjData adj781) (witnessData witness781) = true := Eq.refl true

private theorem scores781 : scoresCheck 11 2 (witnessData witness781) scaled781.toList = true := Eq.refl true

private theorem margin781 : marginCheck 11 (adjData adj781) scaled781.toList = true := Eq.refl true

private def vertices781 : Vector code781.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code781.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code781.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code781.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code781.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code781.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code781.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code781.extra 4))⟩]

private def edges781 : List (code781.Vertex × code781.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code781.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code781.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code781.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code781.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code781.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code781.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code781.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code781.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code781.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code781.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code781.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code781.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code781.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code781.extra 4))⟩, Sum.inl 3)]

private theorem increasing781 : MostafaCompact.increasing (vertices781.toList.map (vertexKey code781)) = true := Eq.refl true

private theorem verticesChecked781 : (letI := codeOrder code781; vertexVector code781.Vertex) = vertices781 :=
  vertexVector_of_increasing code781 vertices781 increasing781

private theorem edgesChecked781 : ((orderedEdges code781) == edges781) = true := Eq.refl true

private theorem adjRaw781 : ((predecessorsFrom code781 vertices781 edges781).toList == adj781.toList) = true := Eq.refl true

private theorem adjChecked781 : (letI := codeOrder code781; indexedPredecessors code781.graph) = adj781 := by
  rw [← predecessorsFrom_eq, verticesChecked781, beq_iff_eq.mp edgesChecked781]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw781)

private theorem serial781 : serialCode code781 = [17, 288, 307, 560, 563] := Eq.refl [17, 288, 307, 560, 563]

private theorem decoded781 : decodeKey 4 [17, 288, 307, 560, 563] = some code781 := by
  rw [← serial781]
  exact decodeKey_serial code781 (by decide) (by decide +kernel)

private def code782 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 3, 1, 2].get⟩

private def adj782 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2], [1, 3, 5], [2, 8, 9], [7, 8, 10], [2, 6], [5, 7], [4, 6], [3, 4], [3, 10], [4, 9]]

private def witness782 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (4, 1), (4, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (3, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (2, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (1, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 2)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled782 : Vector Nat 11 := #v[0, 18, 42, 32, 16, 15, 11, 10, 10, 9, 5]

private theorem bfs782 : bfsCheck 11 (adjData adj782) (witnessData witness782) = true := Eq.refl true

private theorem scores782 : scoresCheck 11 2 (witnessData witness782) scaled782.toList = true := Eq.refl true

private theorem margin782 : marginCheck 11 (adjData adj782) scaled782.toList = true := Eq.refl true

private def vertices782 : Vector code782.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code782.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code782.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code782.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code782.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code782.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code782.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code782.extra 4))⟩]

private def edges782 : List (code782.Vertex × code782.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code782.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code782.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code782.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code782.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code782.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code782.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code782.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code782.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code782.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code782.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code782.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code782.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code782.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code782.extra 4))⟩, Sum.inl 3)]

private theorem increasing782 : MostafaCompact.increasing (vertices782.toList.map (vertexKey code782)) = true := Eq.refl true

private theorem verticesChecked782 : (letI := codeOrder code782; vertexVector code782.Vertex) = vertices782 :=
  vertexVector_of_increasing code782 vertices782 increasing782

private theorem edgesChecked782 : ((orderedEdges code782) == edges782) = true := Eq.refl true

private theorem adjRaw782 : ((predecessorsFrom code782 vertices782 edges782).toList == adj782.toList) = true := Eq.refl true

private theorem adjChecked782 : (letI := codeOrder code782; indexedPredecessors code782.graph) = adj782 := by
  rw [← predecessorsFrom_eq, verticesChecked782, beq_iff_eq.mp edgesChecked782]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw782)

private theorem serial782 : serialCode code782 = [17, 288, 307, 561, 562] := Eq.refl [17, 288, 307, 561, 562]

private theorem decoded782 : decodeKey 4 [17, 288, 307, 561, 562] = some code782 := by
  rw [← serial782]
  exact decodeKey_serial code782 (by decide) (by decide +kernel)

private def code783 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 4, 0, 2].get⟩

private def adj783 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2], [1, 3, 5], [2, 4, 9], [3, 8, 10], [2, 6], [5, 7], [6, 8], [4, 7], [3, 10], [4, 9]]

private def witness783 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (5, 2)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 2)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 2)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 2)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 2)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 2), (3, 1), (4, 1), (4, 2), (3, 2), (0, 1), (1, 1)], #v[(5, 2), (4, 2), (3, 2), (2, 2), (1, 1), (4, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled783 : Vector Nat 11 := #v[0, 18, 44, 35, 25, 16, 10, 8, 12, 5, 3]

private theorem bfs783 : bfsCheck 11 (adjData adj783) (witnessData witness783) = true := Eq.refl true

private theorem scores783 : scoresCheck 11 2 (witnessData witness783) scaled783.toList = true := Eq.refl true

private theorem margin783 : marginCheck 11 (adjData adj783) scaled783.toList = true := Eq.refl true

private def vertices783 : Vector code783.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code783.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code783.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code783.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code783.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code783.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code783.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code783.extra 4))⟩]

private def edges783 : List (code783.Vertex × code783.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code783.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code783.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code783.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code783.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code783.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code783.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code783.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code783.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code783.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code783.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code783.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code783.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code783.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code783.extra 4))⟩, Sum.inl 3)]

private theorem increasing783 : MostafaCompact.increasing (vertices783.toList.map (vertexKey code783)) = true := Eq.refl true

private theorem verticesChecked783 : (letI := codeOrder code783; vertexVector code783.Vertex) = vertices783 :=
  vertexVector_of_increasing code783 vertices783 increasing783

private theorem edgesChecked783 : ((orderedEdges code783) == edges783) = true := Eq.refl true

private theorem adjRaw783 : ((predecessorsFrom code783 vertices783 edges783).toList == adj783.toList) = true := Eq.refl true

private theorem adjChecked783 : (letI := codeOrder code783; indexedPredecessors code783.graph) = adj783 := by
  rw [← predecessorsFrom_eq, verticesChecked783, beq_iff_eq.mp edgesChecked783]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw783)

private theorem serial783 : serialCode code783 = [17, 288, 308, 560, 562] := Eq.refl [17, 288, 308, 560, 562]

private theorem decoded783 : decodeKey 4 [17, 288, 308, 560, 562] = some code783 := by
  rw [← serial783]
  exact decodeKey_serial code783 (by decide) (by decide +kernel)

private def code784 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 4, 1, 1].get⟩

private def adj784 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2], [1, 3, 5], [2, 9, 10], [8, 9, 10], [2, 6], [5, 7], [6, 8], [4, 7], [3, 4], [3, 4]]

private def witness784 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (5, 2), (3, 1), (4, 1), (5, 1), (6, 3), (4, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (4, 2), (2, 1), (3, 1), (4, 1), (5, 3), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (3, 2), (1, 1), (2, 1), (3, 1), (4, 3), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 2), (2, 1), (3, 1), (4, 3), (3, 2), (1, 1), (1, 1)], #v[(5, 2), (4, 2), (3, 2), (2, 2), (0, 1), (4, 3), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (4, 3), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 2), (4, 2)], #v[(5, 1), (4, 1), (3, 1), (4, 3), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(6, 3), (5, 3), (4, 3), (3, 2), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (0, 1), (2, 2)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (2, 2), (0, 1)]]

private def scaled784 : Vector Nat 11 := #v[0, 54, 132, 91, 55, 56, 40, 32, 36, 25, 25]

private theorem bfs784 : bfsCheck 11 (adjData adj784) (witnessData witness784) = true := Eq.refl true

private theorem scores784 : scoresCheck 11 6 (witnessData witness784) scaled784.toList = true := Eq.refl true

private theorem margin784 : marginCheck 11 (adjData adj784) scaled784.toList = true := Eq.refl true

private def vertices784 : Vector code784.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code784.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code784.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code784.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code784.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code784.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code784.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code784.extra 4))⟩]

private def edges784 : List (code784.Vertex × code784.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code784.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code784.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code784.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code784.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code784.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code784.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code784.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code784.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code784.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code784.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code784.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code784.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code784.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code784.extra 4))⟩, Sum.inl 3)]

private theorem increasing784 : MostafaCompact.increasing (vertices784.toList.map (vertexKey code784)) = true := Eq.refl true

private theorem verticesChecked784 : (letI := codeOrder code784; vertexVector code784.Vertex) = vertices784 :=
  vertexVector_of_increasing code784 vertices784 increasing784

private theorem edgesChecked784 : ((orderedEdges code784) == edges784) = true := Eq.refl true

private theorem adjRaw784 : ((predecessorsFrom code784 vertices784 edges784).toList == adj784.toList) = true := Eq.refl true

private theorem adjChecked784 : (letI := codeOrder code784; indexedPredecessors code784.graph) = adj784 := by
  rw [← predecessorsFrom_eq, verticesChecked784, beq_iff_eq.mp edgesChecked784]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw784)

private theorem serial784 : serialCode code784 = [17, 288, 308, 561, 561] := Eq.refl [17, 288, 308, 561, 561]

private theorem decoded784 : decodeKey 4 [17, 288, 308, 561, 561] = some code784 := by
  rw [← serial784]
  exact decodeKey_serial code784 (by decide) (by decide +kernel)

private def code785 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 5, 0, 1].get⟩

private def adj785 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2], [1, 3, 5], [2, 4, 10], [3, 9, 10], [2, 6], [5, 7], [6, 8], [7, 9], [4, 8], [3, 4]]

private def witness785 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1)], #v[(6, 2), (5, 2), (4, 2), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (0, 1)]]

private def scaled785 : Vector Nat 11 := #v[0, 18, 45, 29, 21, 21, 15, 11, 11, 15, 0]

private theorem bfs785 : bfsCheck 11 (adjData adj785) (witnessData witness785) = true := Eq.refl true

private theorem scores785 : scoresCheck 11 2 (witnessData witness785) scaled785.toList = true := Eq.refl true

private theorem margin785 : marginCheck 11 (adjData adj785) scaled785.toList = true := Eq.refl true

private def vertices785 : Vector code785.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code785.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code785.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code785.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code785.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code785.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code785.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code785.extra 4))⟩]

private def edges785 : List (code785.Vertex × code785.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code785.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code785.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code785.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code785.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code785.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code785.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code785.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code785.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code785.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code785.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code785.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code785.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code785.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code785.extra 4))⟩, Sum.inl 3)]

private theorem increasing785 : MostafaCompact.increasing (vertices785.toList.map (vertexKey code785)) = true := Eq.refl true

private theorem verticesChecked785 : (letI := codeOrder code785; vertexVector code785.Vertex) = vertices785 :=
  vertexVector_of_increasing code785 vertices785 increasing785

private theorem edgesChecked785 : ((orderedEdges code785) == edges785) = true := Eq.refl true

private theorem adjRaw785 : ((predecessorsFrom code785 vertices785 edges785).toList == adj785.toList) = true := Eq.refl true

private theorem adjChecked785 : (letI := codeOrder code785; indexedPredecessors code785.graph) = adj785 := by
  rw [← predecessorsFrom_eq, verticesChecked785, beq_iff_eq.mp edgesChecked785]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw785)

private theorem serial785 : serialCode code785 = [17, 288, 309, 560, 561] := Eq.refl [17, 288, 309, 560, 561]

private theorem decoded785 : decodeKey 4 [17, 288, 309, 560, 561] = some code785 := by
  rw [← serial785]
  exact decodeKey_serial code785 (by decide) (by decide +kernel)

private def code786 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 1, 0, 4].get⟩

private def adj786 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2], [1, 4, 6], [4, 5, 7], [2, 3], [3, 6, 10], [2, 5], [3, 8], [7, 9], [8, 10], [5, 9]]

private def witness786 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (4, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (3, 2), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 2), (4, 2), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled786 : Vector Nat 11 := #v[0, 18, 34, 29, 18, 29, 18, 14, 5, 5, 14]

private theorem bfs786 : bfsCheck 11 (adjData adj786) (witnessData witness786) = true := Eq.refl true

private theorem scores786 : scoresCheck 11 2 (witnessData witness786) scaled786.toList = true := Eq.refl true

private theorem margin786 : marginCheck 11 (adjData adj786) scaled786.toList = true := Eq.refl true

private def vertices786 : Vector code786.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code786.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code786.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code786.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code786.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code786.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code786.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code786.extra 4))⟩]

private def edges786 : List (code786.Vertex × code786.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code786.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code786.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code786.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code786.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code786.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code786.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code786.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code786.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code786.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code786.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code786.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code786.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code786.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code786.extra 4))⟩, Sum.inl 3)]

private theorem increasing786 : MostafaCompact.increasing (vertices786.toList.map (vertexKey code786)) = true := Eq.refl true

private theorem verticesChecked786 : (letI := codeOrder code786; vertexVector code786.Vertex) = vertices786 :=
  vertexVector_of_increasing code786 vertices786 increasing786

private theorem edgesChecked786 : ((orderedEdges code786) == edges786) = true := Eq.refl true

private theorem adjRaw786 : ((predecessorsFrom code786 vertices786 edges786).toList == adj786.toList) = true := Eq.refl true

private theorem adjChecked786 : (letI := codeOrder code786; indexedPredecessors code786.graph) = adj786 := by
  rw [← predecessorsFrom_eq, verticesChecked786, beq_iff_eq.mp edgesChecked786]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw786)

private theorem serial786 : serialCode code786 = [17, 289, 305, 560, 564] := Eq.refl [17, 289, 305, 560, 564]

private theorem decoded786 : decodeKey 4 [17, 289, 305, 560, 564] = some code786 := by
  rw [← serial786]
  exact decodeKey_serial code786 (by decide) (by decide +kernel)

private def code787 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 1, 1, 3].get⟩

private def adj787 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2], [1, 4, 6], [4, 7, 8], [2, 3], [6, 7, 10], [2, 5], [3, 5], [3, 9], [8, 10], [5, 9]]

private def witness787 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (4, 1), (3, 1), (5, 2), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 2), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 2), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (1, 1), (1, 1), (2, 1), (3, 2)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (2, 1), (2, 1), (3, 1), (4, 3)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 2), (0, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1), (4, 3), (3, 1), (2, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (3, 2), (4, 3), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (2, 1), (3, 1), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 2), (4, 3), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled787 : Vector Nat 11 := #v[0, 54, 112, 77, 59, 77, 59, 22, 29, 16, 29]

private theorem bfs787 : bfsCheck 11 (adjData adj787) (witnessData witness787) = true := Eq.refl true

private theorem scores787 : scoresCheck 11 6 (witnessData witness787) scaled787.toList = true := Eq.refl true

private theorem margin787 : marginCheck 11 (adjData adj787) scaled787.toList = true := Eq.refl true

private def vertices787 : Vector code787.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code787.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code787.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code787.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code787.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code787.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code787.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code787.extra 4))⟩]

private def edges787 : List (code787.Vertex × code787.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code787.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code787.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code787.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code787.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code787.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code787.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code787.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code787.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code787.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code787.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code787.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code787.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code787.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code787.extra 4))⟩, Sum.inl 3)]

private theorem increasing787 : MostafaCompact.increasing (vertices787.toList.map (vertexKey code787)) = true := Eq.refl true

private theorem verticesChecked787 : (letI := codeOrder code787; vertexVector code787.Vertex) = vertices787 :=
  vertexVector_of_increasing code787 vertices787 increasing787

private theorem edgesChecked787 : ((orderedEdges code787) == edges787) = true := Eq.refl true

private theorem adjRaw787 : ((predecessorsFrom code787 vertices787 edges787).toList == adj787.toList) = true := Eq.refl true

private theorem adjChecked787 : (letI := codeOrder code787; indexedPredecessors code787.graph) = adj787 := by
  rw [← predecessorsFrom_eq, verticesChecked787, beq_iff_eq.mp edgesChecked787]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw787)

private theorem serial787 : serialCode code787 = [17, 289, 305, 561, 563] := Eq.refl [17, 289, 305, 561, 563]

private theorem decoded787 : decodeKey 4 [17, 289, 305, 561, 563] = some code787 := by
  rw [← serial787]
  exact decodeKey_serial code787 (by decide) (by decide +kernel)

private def code788 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 1, 2, 2].get⟩

private def adj788 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2], [1, 4, 6], [4, 7, 9], [2, 3], [6, 8, 10], [2, 5], [3, 8], [5, 7], [3, 10], [5, 9]]

private def witness788 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (4, 1), (3, 1), (5, 1), (5, 1), (5, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (4, 1), (4, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (3, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (3, 2), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (3, 1), (2, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 2), (3, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled788 : Vector Nat 11 := #v[0, 18, 38, 24, 20, 24, 20, 6, 6, 6, 6]

private theorem bfs788 : bfsCheck 11 (adjData adj788) (witnessData witness788) = true := Eq.refl true

private theorem scores788 : scoresCheck 11 2 (witnessData witness788) scaled788.toList = true := Eq.refl true

private theorem margin788 : marginCheck 11 (adjData adj788) scaled788.toList = true := Eq.refl true

private def vertices788 : Vector code788.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code788.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code788.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code788.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code788.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code788.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code788.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code788.extra 4))⟩]

private def edges788 : List (code788.Vertex × code788.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code788.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code788.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code788.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code788.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code788.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code788.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code788.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code788.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code788.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code788.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code788.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code788.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code788.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code788.extra 4))⟩, Sum.inl 3)]

private theorem increasing788 : MostafaCompact.increasing (vertices788.toList.map (vertexKey code788)) = true := Eq.refl true

private theorem verticesChecked788 : (letI := codeOrder code788; vertexVector code788.Vertex) = vertices788 :=
  vertexVector_of_increasing code788 vertices788 increasing788

private theorem edgesChecked788 : ((orderedEdges code788) == edges788) = true := Eq.refl true

private theorem adjRaw788 : ((predecessorsFrom code788 vertices788 edges788).toList == adj788.toList) = true := Eq.refl true

private theorem adjChecked788 : (letI := codeOrder code788; indexedPredecessors code788.graph) = adj788 := by
  rw [← predecessorsFrom_eq, verticesChecked788, beq_iff_eq.mp edgesChecked788]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw788)

private theorem serial788 : serialCode code788 = [17, 289, 305, 562, 562] := Eq.refl [17, 289, 305, 562, 562]

private theorem decoded788 : decodeKey 4 [17, 289, 305, 562, 562] = some code788 := by
  rw [← serial788]
  exact decodeKey_serial code788 (by decide) (by decide +kernel)

private def code789 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 2, 0, 3].get⟩

private def adj789 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2], [1, 4, 6], [4, 5, 8], [2, 3], [3, 7, 10], [2, 7], [5, 6], [3, 9], [8, 10], [5, 9]]

private def witness789 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (5, 2), (3, 1), (4, 1), (5, 1), (6, 1), (6, 2)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (4, 2), (2, 1), (3, 1), (4, 1), (5, 1), (5, 2)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (3, 2), (1, 1), (2, 1), (3, 1), (4, 1), (4, 2)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (2, 1), (3, 1), (3, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (2, 1), (0, 1), (1, 1), (4, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 2), (1, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled789 : Vector Nat 11 := #v[0, 18, 37, 33, 26, 25, 13, 14, 10, 2, 6]

private theorem bfs789 : bfsCheck 11 (adjData adj789) (witnessData witness789) = true := Eq.refl true

private theorem scores789 : scoresCheck 11 2 (witnessData witness789) scaled789.toList = true := Eq.refl true

private theorem margin789 : marginCheck 11 (adjData adj789) scaled789.toList = true := Eq.refl true

private def vertices789 : Vector code789.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code789.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code789.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code789.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code789.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code789.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code789.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code789.extra 4))⟩]

private def edges789 : List (code789.Vertex × code789.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code789.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code789.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code789.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code789.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code789.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code789.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code789.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code789.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code789.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code789.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code789.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code789.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code789.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code789.extra 4))⟩, Sum.inl 3)]

private theorem increasing789 : MostafaCompact.increasing (vertices789.toList.map (vertexKey code789)) = true := Eq.refl true

private theorem verticesChecked789 : (letI := codeOrder code789; vertexVector code789.Vertex) = vertices789 :=
  vertexVector_of_increasing code789 vertices789 increasing789

private theorem edgesChecked789 : ((orderedEdges code789) == edges789) = true := Eq.refl true

private theorem adjRaw789 : ((predecessorsFrom code789 vertices789 edges789).toList == adj789.toList) = true := Eq.refl true

private theorem adjChecked789 : (letI := codeOrder code789; indexedPredecessors code789.graph) = adj789 := by
  rw [← predecessorsFrom_eq, verticesChecked789, beq_iff_eq.mp edgesChecked789]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw789)

private theorem serial789 : serialCode code789 = [17, 289, 306, 560, 563] := Eq.refl [17, 289, 306, 560, 563]

private theorem decoded789 : decodeKey 4 [17, 289, 306, 560, 563] = some code789 := by
  rw [← serial789]
  exact decodeKey_serial code789 (by decide) (by decide +kernel)

private def code790 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 2, 1, 2].get⟩

private def adj790 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2], [1, 4, 6], [4, 8, 9], [2, 3], [7, 8, 10], [2, 7], [5, 6], [3, 5], [3, 10], [5, 9]]

private def witness790 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (5, 1), (6, 2)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 2)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 2)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (1, 1), (1, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 2), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled790 : Vector Nat 11 := #v[0, 18, 39, 26, 24, 18, 17, 16, 6, 7, 5]

private theorem bfs790 : bfsCheck 11 (adjData adj790) (witnessData witness790) = true := Eq.refl true

private theorem scores790 : scoresCheck 11 2 (witnessData witness790) scaled790.toList = true := Eq.refl true

private theorem margin790 : marginCheck 11 (adjData adj790) scaled790.toList = true := Eq.refl true

private def vertices790 : Vector code790.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code790.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code790.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code790.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code790.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code790.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code790.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code790.extra 4))⟩]

private def edges790 : List (code790.Vertex × code790.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code790.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code790.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code790.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code790.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code790.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code790.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code790.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code790.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code790.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code790.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code790.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code790.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code790.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code790.extra 4))⟩, Sum.inl 3)]

private theorem increasing790 : MostafaCompact.increasing (vertices790.toList.map (vertexKey code790)) = true := Eq.refl true

private theorem verticesChecked790 : (letI := codeOrder code790; vertexVector code790.Vertex) = vertices790 :=
  vertexVector_of_increasing code790 vertices790 increasing790

private theorem edgesChecked790 : ((orderedEdges code790) == edges790) = true := Eq.refl true

private theorem adjRaw790 : ((predecessorsFrom code790 vertices790 edges790).toList == adj790.toList) = true := Eq.refl true

private theorem adjChecked790 : (letI := codeOrder code790; indexedPredecessors code790.graph) = adj790 := by
  rw [← predecessorsFrom_eq, verticesChecked790, beq_iff_eq.mp edgesChecked790]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw790)

private theorem serial790 : serialCode code790 = [17, 289, 306, 561, 562] := Eq.refl [17, 289, 306, 561, 562]

private theorem decoded790 : decodeKey 4 [17, 289, 306, 561, 562] = some code790 := by
  rw [← serial790]
  exact decodeKey_serial code790 (by decide) (by decide +kernel)

private def code791 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 3, 0, 2].get⟩

private def adj791 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2], [1, 4, 6], [4, 5, 9], [2, 3], [3, 8, 10], [2, 7], [6, 8], [5, 7], [3, 10], [5, 9]]

private def witness791 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (5, 1), (6, 2)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 2)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 2)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 2)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 2)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 2), (4, 1), (4, 2), (3, 2), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 2), (3, 2), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled791 : Vector Nat 11 := #v[0, 18, 40, 31, 28, 21, 14, 12, 12, 5, 3]

private theorem bfs791 : bfsCheck 11 (adjData adj791) (witnessData witness791) = true := Eq.refl true

private theorem scores791 : scoresCheck 11 2 (witnessData witness791) scaled791.toList = true := Eq.refl true

private theorem margin791 : marginCheck 11 (adjData adj791) scaled791.toList = true := Eq.refl true

private def vertices791 : Vector code791.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code791.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code791.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code791.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code791.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code791.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code791.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code791.extra 4))⟩]

private def edges791 : List (code791.Vertex × code791.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code791.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code791.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code791.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code791.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code791.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code791.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code791.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code791.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code791.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code791.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code791.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code791.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code791.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code791.extra 4))⟩, Sum.inl 3)]

private theorem increasing791 : MostafaCompact.increasing (vertices791.toList.map (vertexKey code791)) = true := Eq.refl true

private theorem verticesChecked791 : (letI := codeOrder code791; vertexVector code791.Vertex) = vertices791 :=
  vertexVector_of_increasing code791 vertices791 increasing791

private theorem edgesChecked791 : ((orderedEdges code791) == edges791) = true := Eq.refl true

private theorem adjRaw791 : ((predecessorsFrom code791 vertices791 edges791).toList == adj791.toList) = true := Eq.refl true

private theorem adjChecked791 : (letI := codeOrder code791; indexedPredecessors code791.graph) = adj791 := by
  rw [← predecessorsFrom_eq, verticesChecked791, beq_iff_eq.mp edgesChecked791]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw791)

private theorem serial791 : serialCode code791 = [17, 289, 307, 560, 562] := Eq.refl [17, 289, 307, 560, 562]

private theorem decoded791 : decodeKey 4 [17, 289, 307, 560, 562] = some code791 := by
  rw [← serial791]
  exact decodeKey_serial code791 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 780).take 12 = [[17, 288, 306, 562, 562], [17, 288, 307, 560, 563], [17, 288, 307, 561, 562], [17, 288, 308, 560, 562], [17, 288, 308, 561, 561], [17, 288, 309, 560, 561], [17, 289, 305, 560, 564], [17, 289, 305, 561, 563], [17, 289, 305, 562, 562], [17, 289, 306, 560, 563], [17, 289, 306, 561, 562], [17, 289, 307, 560, 562]] :=
  Eq.refl [[17, 288, 306, 562, 562], [17, 288, 307, 560, 563], [17, 288, 307, 561, 562], [17, 288, 308, 560, 562], [17, 288, 308, 561, 561], [17, 288, 309, 560, 561], [17, 289, 305, 560, 564], [17, 289, 305, 561, 563], [17, 289, 305, 562, 562], [17, 289, 306, 560, 563], [17, 289, 306, 561, 562], [17, 289, 307, 560, 562]]

theorem slice780 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 780 12 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded780 (MostafaFinal.strict_of_compact code780 adj780 witness780
    scaled780 2 adjChecked780.symm bfs780 scores780 margin780)
  (scoresOn_cons decoded781 (MostafaFinal.strict_of_compact code781 adj781 witness781
    scaled781 2 adjChecked781.symm bfs781 scores781 margin781)
  (scoresOn_cons decoded782 (MostafaFinal.strict_of_compact code782 adj782 witness782
    scaled782 2 adjChecked782.symm bfs782 scores782 margin782)
  (scoresOn_cons decoded783 (MostafaFinal.strict_of_compact code783 adj783 witness783
    scaled783 2 adjChecked783.symm bfs783 scores783 margin783)
  (scoresOn_cons decoded784 (MostafaFinal.strict_of_compact code784 adj784 witness784
    scaled784 6 adjChecked784.symm bfs784 scores784 margin784)
  (scoresOn_cons decoded785 (MostafaFinal.strict_of_compact code785 adj785 witness785
    scaled785 2 adjChecked785.symm bfs785 scores785 margin785)
  (scoresOn_cons decoded786 (MostafaFinal.strict_of_compact code786 adj786 witness786
    scaled786 2 adjChecked786.symm bfs786 scores786 margin786)
  (scoresOn_cons decoded787 (MostafaFinal.strict_of_compact code787 adj787 witness787
    scaled787 6 adjChecked787.symm bfs787 scores787 margin787)
  (scoresOn_cons decoded788 (MostafaFinal.strict_of_compact code788 adj788 witness788
    scaled788 2 adjChecked788.symm bfs788 scores788 margin788)
  (scoresOn_cons decoded789 (MostafaFinal.strict_of_compact code789 adj789 witness789
    scaled789 2 adjChecked789.symm bfs789 scores789 margin789)
  (scoresOn_cons decoded790 (MostafaFinal.strict_of_compact code790 adj790 witness790
    scaled790 2 adjChecked790.symm bfs790 scores790 margin790)
  (scoresOn_cons decoded791 (MostafaFinal.strict_of_compact code791 adj791 witness791
    scaled791 2 adjChecked791.symm bfs791 scores791 margin791)
  (scoresOn_nil 4)))))))))))))

end Orbit4At780N12Extra
