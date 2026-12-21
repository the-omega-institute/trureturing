/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From0600/Orbit4At720N12Extra
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 720 through 731. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At720N12Extra

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code720 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 2, 1, 1].get⟩

private def adj720 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 8, 9], [7, 8, 9], [2, 7], [5, 6], [4, 5], [4, 5]]

private def witness720 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (6, 3), (4, 1), (5, 1), (5, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (5, 3), (3, 1), (4, 1), (4, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 3), (1, 1), (2, 1), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (4, 3), (2, 1), (3, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 2), (2, 1), (3, 3), (1, 1), (1, 1)], #v[(6, 3), (5, 3), (3, 3), (4, 3), (2, 2), (0, 1), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 2), (3, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 3), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (3, 2), (2, 1), (0, 1), (2, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (3, 2), (2, 1), (2, 2), (0, 1)]]

private def scaled720 : Vector Nat 10 := #v[0, 48, 122, 84, 73, 25, 34, 20, 13, 13]

private theorem bfs720 : bfsCheck 10 (adjData adj720) (witnessData witness720) = true := Eq.refl true

private theorem scores720 : scoresCheck 10 6 (witnessData witness720) scaled720.toList = true := Eq.refl true

private theorem margin720 : marginCheck 10 (adjData adj720) scaled720.toList = true := Eq.refl true

private def vertices720 : Vector code720.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code720.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code720.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code720.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code720.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code720.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code720.extra 4))⟩]

private def edges720 : List (code720.Vertex × code720.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code720.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code720.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code720.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code720.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code720.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code720.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code720.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code720.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code720.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code720.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code720.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code720.extra 4))⟩, Sum.inl 3)]

private theorem increasing720 : MostafaCompact.increasing (vertices720.toList.map (vertexKey code720)) = true := Eq.refl true

private theorem verticesChecked720 : (letI := codeOrder code720; vertexVector code720.Vertex) = vertices720 :=
  vertexVector_of_increasing code720 vertices720 increasing720

private theorem edgesChecked720 : ((orderedEdges code720) == edges720) = true := Eq.refl true

private theorem adjRaw720 : ((predecessorsFrom code720 vertices720 edges720).toList == adj720.toList) = true := Eq.refl true

private theorem adjChecked720 : (letI := codeOrder code720; indexedPredecessors code720.graph) = adj720 := by
  rw [← predecessorsFrom_eq, verticesChecked720, beq_iff_eq.mp edgesChecked720]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw720)

private theorem serial720 : serialCode code720 = [18, 288, 306, 561, 561] := Eq.refl [18, 288, 306, 561, 561]

private theorem decoded720 : decodeKey 4 [18, 288, 306, 561, 561] = some code720 := by
  rw [← serial720]
  exact decodeKey_serial code720 (by decide) (by decide +kernel)

private def code721 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 3, 0, 1].get⟩

private def adj721 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 5, 9], [4, 8, 9], [2, 7], [6, 8], [5, 7], [4, 5]]

private def witness721 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (3, 2), (2, 1), (1, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1)]]

private def scaled721 : Vector Nat 10 := #v[0, 16, 42, 28, 23, 11, 13, 7, 6, 0]

private theorem bfs721 : bfsCheck 10 (adjData adj721) (witnessData witness721) = true := Eq.refl true

private theorem scores721 : scoresCheck 10 2 (witnessData witness721) scaled721.toList = true := Eq.refl true

private theorem margin721 : marginCheck 10 (adjData adj721) scaled721.toList = true := Eq.refl true

private def vertices721 : Vector code721.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code721.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code721.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code721.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code721.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code721.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code721.extra 4))⟩]

private def edges721 : List (code721.Vertex × code721.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code721.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code721.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code721.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code721.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code721.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code721.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code721.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code721.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code721.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code721.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code721.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code721.extra 4))⟩, Sum.inl 3)]

private theorem increasing721 : MostafaCompact.increasing (vertices721.toList.map (vertexKey code721)) = true := Eq.refl true

private theorem verticesChecked721 : (letI := codeOrder code721; vertexVector code721.Vertex) = vertices721 :=
  vertexVector_of_increasing code721 vertices721 increasing721

private theorem edgesChecked721 : ((orderedEdges code721) == edges721) = true := Eq.refl true

private theorem adjRaw721 : ((predecessorsFrom code721 vertices721 edges721).toList == adj721.toList) = true := Eq.refl true

private theorem adjChecked721 : (letI := codeOrder code721; indexedPredecessors code721.graph) = adj721 := by
  rw [← predecessorsFrom_eq, verticesChecked721, beq_iff_eq.mp edgesChecked721]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw721)

private theorem serial721 : serialCode code721 = [18, 288, 307, 560, 561] := Eq.refl [18, 288, 307, 560, 561]

private theorem decoded721 : decodeKey 4 [18, 288, 307, 560, 561] = some code721 := by
  rw [← serial721]
  exact decodeKey_serial code721 (by decide) (by decide +kernel)

private def code722 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 1, 1, 0, 2].get⟩

private def adj722 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 6, 8], [2, 4], [4, 7, 9], [2, 6], [4, 9], [6, 8]]

private def witness722 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (5, 1), (4, 1), (6, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (4, 1), (3, 1), (5, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (2, 2), (3, 2), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 2), (3, 2), (1, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled722 : Vector Nat 10 := #v[0, 16, 38, 28, 16, 16, 16, 16, 2, 2]

private theorem bfs722 : bfsCheck 10 (adjData adj722) (witnessData witness722) = true := Eq.refl true

private theorem scores722 : scoresCheck 10 2 (witnessData witness722) scaled722.toList = true := Eq.refl true

private theorem margin722 : marginCheck 10 (adjData adj722) scaled722.toList = true := Eq.refl true

private def vertices722 : Vector code722.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code722.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code722.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code722.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code722.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code722.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code722.extra 4))⟩]

private def edges722 : List (code722.Vertex × code722.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code722.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code722.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code722.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code722.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code722.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code722.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code722.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code722.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code722.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code722.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code722.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code722.extra 4))⟩, Sum.inl 3)]

private theorem increasing722 : MostafaCompact.increasing (vertices722.toList.map (vertexKey code722)) = true := Eq.refl true

private theorem verticesChecked722 : (letI := codeOrder code722; vertexVector code722.Vertex) = vertices722 :=
  vertexVector_of_increasing code722 vertices722 increasing722

private theorem edgesChecked722 : ((orderedEdges code722) == edges722) = true := Eq.refl true

private theorem adjRaw722 : ((predecessorsFrom code722 vertices722 edges722).toList == adj722.toList) = true := Eq.refl true

private theorem adjChecked722 : (letI := codeOrder code722; indexedPredecessors code722.graph) = adj722 := by
  rw [← predecessorsFrom_eq, verticesChecked722, beq_iff_eq.mp edgesChecked722]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw722)

private theorem serial722 : serialCode code722 = [18, 289, 305, 560, 562] := Eq.refl [18, 289, 305, 560, 562]

private theorem decoded722 : decodeKey 4 [18, 289, 305, 560, 562] = some code722 := by
  rw [← serial722]
  exact decodeKey_serial code722 (by decide) (by decide +kernel)

private def code723 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 1, 1, 1, 1].get⟩

private def adj723 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 8, 9], [2, 4], [7, 8, 9], [2, 6], [4, 6], [4, 6]]

private def witness723 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (5, 1), (4, 1), (6, 2), (6, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (4, 1), (3, 1), (5, 2), (5, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 2), (3, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 2), (4, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 2), (3, 3), (1, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 3), (2, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 2), (3, 3), (0, 1), (1, 1), (1, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 3), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (1, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 2)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (1, 1), (2, 1), (1, 1), (2, 1), (2, 2), (0, 1)]]

private def scaled723 : Vector Nat 10 := #v[0, 48, 118, 84, 43, 50, 43, 50, 7, 7]

private theorem bfs723 : bfsCheck 10 (adjData adj723) (witnessData witness723) = true := Eq.refl true

private theorem scores723 : scoresCheck 10 6 (witnessData witness723) scaled723.toList = true := Eq.refl true

private theorem margin723 : marginCheck 10 (adjData adj723) scaled723.toList = true := Eq.refl true

private def vertices723 : Vector code723.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code723.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code723.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code723.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code723.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code723.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code723.extra 4))⟩]

private def edges723 : List (code723.Vertex × code723.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code723.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code723.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code723.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code723.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code723.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code723.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code723.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code723.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code723.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code723.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code723.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code723.extra 4))⟩, Sum.inl 3)]

private theorem increasing723 : MostafaCompact.increasing (vertices723.toList.map (vertexKey code723)) = true := Eq.refl true

private theorem verticesChecked723 : (letI := codeOrder code723; vertexVector code723.Vertex) = vertices723 :=
  vertexVector_of_increasing code723 vertices723 increasing723

private theorem edgesChecked723 : ((orderedEdges code723) == edges723) = true := Eq.refl true

private theorem adjRaw723 : ((predecessorsFrom code723 vertices723 edges723).toList == adj723.toList) = true := Eq.refl true

private theorem adjChecked723 : (letI := codeOrder code723; indexedPredecessors code723.graph) = adj723 := by
  rw [← predecessorsFrom_eq, verticesChecked723, beq_iff_eq.mp edgesChecked723]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw723)

private theorem serial723 : serialCode code723 = [18, 289, 305, 561, 561] := Eq.refl [18, 289, 305, 561, 561]

private theorem decoded723 : decodeKey 4 [18, 289, 305, 561, 561] = some code723 := by
  rw [← serial723]
  exact decodeKey_serial code723 (by decide) (by decide +kernel)

private def code724 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 1, 2, 0, 1].get⟩

private def adj724 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 6, 9], [2, 4], [4, 8, 9], [2, 8], [6, 7], [4, 6]]

private def witness724 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (6, 2), (4, 1), (5, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (5, 2), (3, 1), (4, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (3, 2), (1, 1), (2, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 2), (2, 1), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 2), (1, 1), (1, 1), (0, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (0, 1)]]

private def scaled724 : Vector Nat 10 := #v[0, 16, 40, 28, 17, 21, 8, 13, 9, 0]

private theorem bfs724 : bfsCheck 10 (adjData adj724) (witnessData witness724) = true := Eq.refl true

private theorem scores724 : scoresCheck 10 2 (witnessData witness724) scaled724.toList = true := Eq.refl true

private theorem margin724 : marginCheck 10 (adjData adj724) scaled724.toList = true := Eq.refl true

private def vertices724 : Vector code724.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code724.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code724.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code724.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code724.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code724.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code724.extra 4))⟩]

private def edges724 : List (code724.Vertex × code724.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code724.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code724.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code724.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code724.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code724.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code724.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code724.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code724.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code724.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code724.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code724.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code724.extra 4))⟩, Sum.inl 3)]

private theorem increasing724 : MostafaCompact.increasing (vertices724.toList.map (vertexKey code724)) = true := Eq.refl true

private theorem verticesChecked724 : (letI := codeOrder code724; vertexVector code724.Vertex) = vertices724 :=
  vertexVector_of_increasing code724 vertices724 increasing724

private theorem edgesChecked724 : ((orderedEdges code724) == edges724) = true := Eq.refl true

private theorem adjRaw724 : ((predecessorsFrom code724 vertices724 edges724).toList == adj724.toList) = true := Eq.refl true

private theorem adjChecked724 : (letI := codeOrder code724; indexedPredecessors code724.graph) = adj724 := by
  rw [← predecessorsFrom_eq, verticesChecked724, beq_iff_eq.mp edgesChecked724]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw724)

private theorem serial724 : serialCode code724 = [18, 289, 306, 560, 561] := Eq.refl [18, 289, 306, 560, 561]

private theorem decoded724 : decodeKey 4 [18, 289, 306, 560, 561] = some code724 := by
  rw [← serial724]
  exact decodeKey_serial code724 (by decide) (by decide +kernel)

private def code725 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 0, 0, 3].get⟩

private def adj725 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [4, 5, 6], [1, 6], [2, 5, 7], [2, 4, 9], [2, 3], [4, 8], [7, 9], [5, 8]]

private def witness725 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (5, 1), (3, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (4, 1), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (2, 1), (2, 1), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled725 : Vector Nat 10 := #v[0, 16, 40, 28, 17, 17, 36, 7, 2, 7]

private theorem bfs725 : bfsCheck 10 (adjData adj725) (witnessData witness725) = true := Eq.refl true

private theorem scores725 : scoresCheck 10 2 (witnessData witness725) scaled725.toList = true := Eq.refl true

private theorem margin725 : marginCheck 10 (adjData adj725) scaled725.toList = true := Eq.refl true

private def vertices725 : Vector code725.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code725.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code725.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code725.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code725.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code725.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code725.extra 4))⟩]

private def edges725 : List (code725.Vertex × code725.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code725.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code725.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code725.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code725.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code725.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code725.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code725.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code725.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code725.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code725.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code725.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code725.extra 4))⟩, Sum.inl 3)]

private theorem increasing725 : MostafaCompact.increasing (vertices725.toList.map (vertexKey code725)) = true := Eq.refl true

private theorem verticesChecked725 : (letI := codeOrder code725; vertexVector code725.Vertex) = vertices725 :=
  vertexVector_of_increasing code725 vertices725 increasing725

private theorem edgesChecked725 : ((orderedEdges code725) == edges725) = true := Eq.refl true

private theorem adjRaw725 : ((predecessorsFrom code725 vertices725 edges725).toList == adj725.toList) = true := Eq.refl true

private theorem adjChecked725 : (letI := codeOrder code725; indexedPredecessors code725.graph) = adj725 := by
  rw [← predecessorsFrom_eq, verticesChecked725, beq_iff_eq.mp edgesChecked725]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw725)

private theorem serial725 : serialCode code725 = [19, 288, 304, 560, 563] := Eq.refl [19, 288, 304, 560, 563]

private theorem decoded725 : decodeKey 4 [19, 288, 304, 560, 563] = some code725 := by
  rw [← serial725]
  exact decodeKey_serial code725 (by decide) (by decide +kernel)

private def code726 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 0, 1, 2].get⟩

private def adj726 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [4, 5, 6], [1, 6], [2, 7, 8], [2, 7, 9], [2, 3], [4, 5], [4, 9], [5, 8]]

private def witness726 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (5, 1), (3, 1), (6, 2), (6, 1), (6, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (4, 1), (2, 1), (5, 2), (5, 1), (5, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (1, 1), (2, 2), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (1, 1), (4, 2), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 2), (2, 1), (1, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 2), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 2), (3, 1), (3, 1)], #v[(6, 2), (5, 2), (2, 2), (4, 2), (1, 1), (1, 1), (3, 2), (0, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled726 : Vector Nat 10 := #v[0, 16, 41, 28, 17, 17, 36, 1, 2, 2]

private theorem bfs726 : bfsCheck 10 (adjData adj726) (witnessData witness726) = true := Eq.refl true

private theorem scores726 : scoresCheck 10 2 (witnessData witness726) scaled726.toList = true := Eq.refl true

private theorem margin726 : marginCheck 10 (adjData adj726) scaled726.toList = true := Eq.refl true

private def vertices726 : Vector code726.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code726.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code726.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code726.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code726.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code726.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code726.extra 4))⟩]

private def edges726 : List (code726.Vertex × code726.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code726.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code726.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code726.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code726.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code726.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code726.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code726.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code726.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code726.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code726.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code726.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code726.extra 4))⟩, Sum.inl 3)]

private theorem increasing726 : MostafaCompact.increasing (vertices726.toList.map (vertexKey code726)) = true := Eq.refl true

private theorem verticesChecked726 : (letI := codeOrder code726; vertexVector code726.Vertex) = vertices726 :=
  vertexVector_of_increasing code726 vertices726 increasing726

private theorem edgesChecked726 : ((orderedEdges code726) == edges726) = true := Eq.refl true

private theorem adjRaw726 : ((predecessorsFrom code726 vertices726 edges726).toList == adj726.toList) = true := Eq.refl true

private theorem adjChecked726 : (letI := codeOrder code726; indexedPredecessors code726.graph) = adj726 := by
  rw [← predecessorsFrom_eq, verticesChecked726, beq_iff_eq.mp edgesChecked726]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw726)

private theorem serial726 : serialCode code726 = [19, 288, 304, 561, 562] := Eq.refl [19, 288, 304, 561, 562]

private theorem decoded726 : decodeKey 4 [19, 288, 304, 561, 562] = some code726 := by
  rw [← serial726]
  exact decodeKey_serial code726 (by decide) (by decide +kernel)

private def code727 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 1, 0, 2].get⟩

private def adj727 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 5, 8], [4, 7, 9], [2, 3], [2, 5], [4, 9], [5, 8]]

private def witness727 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (6, 2), (3, 1), (5, 1), (6, 1), (7, 3)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (5, 2), (2, 1), (4, 1), (5, 1), (6, 3)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 2), (1, 1), (1, 1), (2, 1), (3, 3)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 2), (1, 1), (3, 1), (4, 1), (5, 3)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 2), (1, 1), (2, 2)], #v[(6, 2), (5, 2), (2, 2), (4, 2), (1, 1), (0, 1), (3, 2), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (0, 1), (2, 1), (3, 1), (4, 3)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 2), (1, 1), (2, 1), (0, 1), (3, 3), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 2), (3, 1), (3, 3), (0, 1), (1, 1)], #v[(7, 3), (6, 3), (3, 3), (5, 3), (2, 2), (1, 1), (4, 3), (2, 1), (1, 1), (0, 1)]]

private def scaled727 : Vector Nat 10 := #v[0, 48, 125, 84, 72, 36, 108, 25, 13, 5]

private theorem bfs727 : bfsCheck 10 (adjData adj727) (witnessData witness727) = true := Eq.refl true

private theorem scores727 : scoresCheck 10 6 (witnessData witness727) scaled727.toList = true := Eq.refl true

private theorem margin727 : marginCheck 10 (adjData adj727) scaled727.toList = true := Eq.refl true

private def vertices727 : Vector code727.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code727.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code727.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code727.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code727.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code727.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code727.extra 4))⟩]

private def edges727 : List (code727.Vertex × code727.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code727.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code727.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code727.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code727.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code727.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code727.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code727.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code727.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code727.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code727.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code727.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code727.extra 4))⟩, Sum.inl 3)]

private theorem increasing727 : MostafaCompact.increasing (vertices727.toList.map (vertexKey code727)) = true := Eq.refl true

private theorem verticesChecked727 : (letI := codeOrder code727; vertexVector code727.Vertex) = vertices727 :=
  vertexVector_of_increasing code727 vertices727 increasing727

private theorem edgesChecked727 : ((orderedEdges code727) == edges727) = true := Eq.refl true

private theorem adjRaw727 : ((predecessorsFrom code727 vertices727 edges727).toList == adj727.toList) = true := Eq.refl true

private theorem adjChecked727 : (letI := codeOrder code727; indexedPredecessors code727.graph) = adj727 := by
  rw [← predecessorsFrom_eq, verticesChecked727, beq_iff_eq.mp edgesChecked727]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw727)

private theorem serial727 : serialCode code727 = [19, 288, 305, 560, 562] := Eq.refl [19, 288, 305, 560, 562]

private theorem decoded727 : decodeKey 4 [19, 288, 305, 560, 562] = some code727 := by
  rw [← serial727]
  exact decodeKey_serial code727 (by decide) (by decide +kernel)

private def code728 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 1, 1, 1].get⟩

private def adj728 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 8, 9], [7, 8, 9], [2, 3], [2, 5], [4, 5], [4, 5]]

private def witness728 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (6, 1), (3, 1), (5, 1), (6, 1), (6, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (5, 1), (2, 1), (4, 1), (5, 1), (5, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (1, 1), (3, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 2), (2, 1), (2, 1), (1, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 2), (0, 1), (3, 1), (1, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (0, 1), (2, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 2)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (1, 1), (3, 1), (2, 1), (2, 2), (0, 1)]]

private def scaled728 : Vector Nat 10 := #v[0, 16, 42, 28, 21, 5, 36, 10, 1, 1]

private theorem bfs728 : bfsCheck 10 (adjData adj728) (witnessData witness728) = true := Eq.refl true

private theorem scores728 : scoresCheck 10 2 (witnessData witness728) scaled728.toList = true := Eq.refl true

private theorem margin728 : marginCheck 10 (adjData adj728) scaled728.toList = true := Eq.refl true

private def vertices728 : Vector code728.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code728.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code728.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code728.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code728.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code728.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code728.extra 4))⟩]

private def edges728 : List (code728.Vertex × code728.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code728.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code728.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code728.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code728.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code728.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code728.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code728.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code728.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code728.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code728.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code728.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code728.extra 4))⟩, Sum.inl 3)]

private theorem increasing728 : MostafaCompact.increasing (vertices728.toList.map (vertexKey code728)) = true := Eq.refl true

private theorem verticesChecked728 : (letI := codeOrder code728; vertexVector code728.Vertex) = vertices728 :=
  vertexVector_of_increasing code728 vertices728 increasing728

private theorem edgesChecked728 : ((orderedEdges code728) == edges728) = true := Eq.refl true

private theorem adjRaw728 : ((predecessorsFrom code728 vertices728 edges728).toList == adj728.toList) = true := Eq.refl true

private theorem adjChecked728 : (letI := codeOrder code728; indexedPredecessors code728.graph) = adj728 := by
  rw [← predecessorsFrom_eq, verticesChecked728, beq_iff_eq.mp edgesChecked728]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw728)

private theorem serial728 : serialCode code728 = [19, 288, 305, 561, 561] := Eq.refl [19, 288, 305, 561, 561]

private theorem decoded728 : decodeKey 4 [19, 288, 305, 561, 561] = some code728 := by
  rw [← serial728]
  exact decodeKey_serial code728 (by decide) (by decide +kernel)

private def code729 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 2, 0, 1].get⟩

private def adj729 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 5, 9], [4, 8, 9], [2, 3], [2, 8], [5, 7], [4, 5]]

private def witness729 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (6, 1), (3, 1), (5, 1), (6, 1), (6, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (5, 1), (2, 1), (4, 1), (5, 1), (5, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (1, 1), (3, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (0, 1), (3, 1), (2, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (0, 1), (2, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 2)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (1, 1), (3, 1), (3, 2), (2, 1), (0, 1)]]

private def scaled729 : Vector Nat 10 := #v[0, 16, 43, 28, 21, 5, 36, 10, 3, 0]

private theorem bfs729 : bfsCheck 10 (adjData adj729) (witnessData witness729) = true := Eq.refl true

private theorem scores729 : scoresCheck 10 2 (witnessData witness729) scaled729.toList = true := Eq.refl true

private theorem margin729 : marginCheck 10 (adjData adj729) scaled729.toList = true := Eq.refl true

private def vertices729 : Vector code729.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code729.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code729.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code729.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code729.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code729.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code729.extra 4))⟩]

private def edges729 : List (code729.Vertex × code729.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code729.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code729.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code729.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code729.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code729.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code729.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code729.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code729.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code729.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code729.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code729.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code729.extra 4))⟩, Sum.inl 3)]

private theorem increasing729 : MostafaCompact.increasing (vertices729.toList.map (vertexKey code729)) = true := Eq.refl true

private theorem verticesChecked729 : (letI := codeOrder code729; vertexVector code729.Vertex) = vertices729 :=
  vertexVector_of_increasing code729 vertices729 increasing729

private theorem edgesChecked729 : ((orderedEdges code729) == edges729) = true := Eq.refl true

private theorem adjRaw729 : ((predecessorsFrom code729 vertices729 edges729).toList == adj729.toList) = true := Eq.refl true

private theorem adjChecked729 : (letI := codeOrder code729; indexedPredecessors code729.graph) = adj729 := by
  rw [← predecessorsFrom_eq, verticesChecked729, beq_iff_eq.mp edgesChecked729]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw729)

private theorem serial729 : serialCode code729 = [19, 288, 306, 560, 561] := Eq.refl [19, 288, 306, 560, 561]

private theorem decoded729 : decodeKey 4 [19, 288, 306, 560, 561] = some code729 := by
  rw [← serial729]
  exact decodeKey_serial code729 (by decide) (by decide +kernel)

private def code730 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 1, 1, 0, 1].get⟩

private def adj730 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [5, 7, 8], [1, 7], [5, 6, 9], [2, 4], [4, 8, 9], [2, 3], [2, 6], [4, 6]]

private def witness730 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 1), (5, 1), (6, 1), (3, 1), (5, 1), (7, 2)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (4, 1), (5, 1), (2, 1), (4, 1), (6, 2)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (3, 2)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (3, 1), (4, 1), (1, 1), (3, 1), (5, 2)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (2, 1), (4, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (1, 1), (2, 1), (1, 1), (4, 2), (2, 1), (0, 1)]]

private def scaled730 : Vector Nat 10 := #v[0, 16, 42, 28, 9, 15, 9, 36, 15, 0]

private theorem bfs730 : bfsCheck 10 (adjData adj730) (witnessData witness730) = true := Eq.refl true

private theorem scores730 : scoresCheck 10 2 (witnessData witness730) scaled730.toList = true := Eq.refl true

private theorem margin730 : marginCheck 10 (adjData adj730) scaled730.toList = true := Eq.refl true

private def vertices730 : Vector code730.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code730.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code730.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code730.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code730.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code730.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code730.extra 4))⟩]

private def edges730 : List (code730.Vertex × code730.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code730.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code730.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code730.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code730.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code730.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code730.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code730.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code730.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code730.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code730.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code730.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code730.extra 4))⟩, Sum.inl 3)]

private theorem increasing730 : MostafaCompact.increasing (vertices730.toList.map (vertexKey code730)) = true := Eq.refl true

private theorem verticesChecked730 : (letI := codeOrder code730; vertexVector code730.Vertex) = vertices730 :=
  vertexVector_of_increasing code730 vertices730 increasing730

private theorem edgesChecked730 : ((orderedEdges code730) == edges730) = true := Eq.refl true

private theorem adjRaw730 : ((predecessorsFrom code730 vertices730 edges730).toList == adj730.toList) = true := Eq.refl true

private theorem adjChecked730 : (letI := codeOrder code730; indexedPredecessors code730.graph) = adj730 := by
  rw [← predecessorsFrom_eq, verticesChecked730, beq_iff_eq.mp edgesChecked730]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw730)

private theorem serial730 : serialCode code730 = [19, 289, 305, 560, 561] := Eq.refl [19, 289, 305, 560, 561]

private theorem decoded730 : decodeKey 4 [19, 289, 305, 560, 561] = some code730 := by
  rw [← serial730]
  exact decodeKey_serial code730 (by decide) (by decide +kernel)

private def code731 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[4, 0, 0, 0, 2].get⟩

private def adj731 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [4, 5, 7], [1, 6], [2, 5, 8], [2, 4, 9], [3, 7], [2, 6], [4, 9], [5, 8]]

private def witness731 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (6, 1), (3, 1), (4, 1), (7, 1), (7, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (5, 1), (2, 1), (3, 1), (6, 1), (6, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (4, 1), (1, 1), (2, 1), (5, 1), (5, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 2)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (3, 1), (0, 1), (1, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (2, 2), (4, 1), (3, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (2, 2), (1, 1), (4, 1), (3, 1), (1, 1), (0, 1)]]

private def scaled731 : Vector Nat 10 := #v[0, 16, 40, 28, 13, 13, 36, 40, 1, 1]

private theorem bfs731 : bfsCheck 10 (adjData adj731) (witnessData witness731) = true := Eq.refl true

private theorem scores731 : scoresCheck 10 2 (witnessData witness731) scaled731.toList = true := Eq.refl true

private theorem margin731 : marginCheck 10 (adjData adj731) scaled731.toList = true := Eq.refl true

private def vertices731 : Vector code731.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code731.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code731.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code731.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code731.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code731.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code731.extra 4))⟩]

private def edges731 : List (code731.Vertex × code731.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code731.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code731.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code731.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code731.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code731.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code731.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code731.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code731.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code731.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code731.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code731.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code731.extra 4))⟩, Sum.inl 3)]

private theorem increasing731 : MostafaCompact.increasing (vertices731.toList.map (vertexKey code731)) = true := Eq.refl true

private theorem verticesChecked731 : (letI := codeOrder code731; vertexVector code731.Vertex) = vertices731 :=
  vertexVector_of_increasing code731 vertices731 increasing731

private theorem edgesChecked731 : ((orderedEdges code731) == edges731) = true := Eq.refl true

private theorem adjRaw731 : ((predecessorsFrom code731 vertices731 edges731).toList == adj731.toList) = true := Eq.refl true

private theorem adjChecked731 : (letI := codeOrder code731; indexedPredecessors code731.graph) = adj731 := by
  rw [← predecessorsFrom_eq, verticesChecked731, beq_iff_eq.mp edgesChecked731]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw731)

private theorem serial731 : serialCode code731 = [20, 288, 304, 560, 562] := Eq.refl [20, 288, 304, 560, 562]

private theorem decoded731 : decodeKey 4 [20, 288, 304, 560, 562] = some code731 := by
  rw [← serial731]
  exact decodeKey_serial code731 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 720).take 12 = [[18, 288, 306, 561, 561], [18, 288, 307, 560, 561], [18, 289, 305, 560, 562], [18, 289, 305, 561, 561], [18, 289, 306, 560, 561], [19, 288, 304, 560, 563], [19, 288, 304, 561, 562], [19, 288, 305, 560, 562], [19, 288, 305, 561, 561], [19, 288, 306, 560, 561], [19, 289, 305, 560, 561], [20, 288, 304, 560, 562]] :=
  Eq.refl [[18, 288, 306, 561, 561], [18, 288, 307, 560, 561], [18, 289, 305, 560, 562], [18, 289, 305, 561, 561], [18, 289, 306, 560, 561], [19, 288, 304, 560, 563], [19, 288, 304, 561, 562], [19, 288, 305, 560, 562], [19, 288, 305, 561, 561], [19, 288, 306, 560, 561], [19, 289, 305, 560, 561], [20, 288, 304, 560, 562]]

theorem slice720 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 720 12 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded720 (MostafaFinal.strict_of_compact code720 adj720 witness720
    scaled720 6 adjChecked720.symm bfs720 scores720 margin720)
  (scoresOn_cons decoded721 (MostafaFinal.strict_of_compact code721 adj721 witness721
    scaled721 2 adjChecked721.symm bfs721 scores721 margin721)
  (scoresOn_cons decoded722 (MostafaFinal.strict_of_compact code722 adj722 witness722
    scaled722 2 adjChecked722.symm bfs722 scores722 margin722)
  (scoresOn_cons decoded723 (MostafaFinal.strict_of_compact code723 adj723 witness723
    scaled723 6 adjChecked723.symm bfs723 scores723 margin723)
  (scoresOn_cons decoded724 (MostafaFinal.strict_of_compact code724 adj724 witness724
    scaled724 2 adjChecked724.symm bfs724 scores724 margin724)
  (scoresOn_cons decoded725 (MostafaFinal.strict_of_compact code725 adj725 witness725
    scaled725 2 adjChecked725.symm bfs725 scores725 margin725)
  (scoresOn_cons decoded726 (MostafaFinal.strict_of_compact code726 adj726 witness726
    scaled726 2 adjChecked726.symm bfs726 scores726 margin726)
  (scoresOn_cons decoded727 (MostafaFinal.strict_of_compact code727 adj727 witness727
    scaled727 6 adjChecked727.symm bfs727 scores727 margin727)
  (scoresOn_cons decoded728 (MostafaFinal.strict_of_compact code728 adj728 witness728
    scaled728 2 adjChecked728.symm bfs728 scores728 margin728)
  (scoresOn_cons decoded729 (MostafaFinal.strict_of_compact code729 adj729 witness729
    scaled729 2 adjChecked729.symm bfs729 scores729 margin729)
  (scoresOn_cons decoded730 (MostafaFinal.strict_of_compact code730 adj730 witness730
    scaled730 2 adjChecked730.symm bfs730 scores730 margin730)
  (scoresOn_cons decoded731 (MostafaFinal.strict_of_compact code731 adj731 witness731
    scaled731 2 adjChecked731.symm bfs731 scores731 margin731)
  (scoresOn_nil 4)))))))))))))

end Orbit4At720N12Extra
