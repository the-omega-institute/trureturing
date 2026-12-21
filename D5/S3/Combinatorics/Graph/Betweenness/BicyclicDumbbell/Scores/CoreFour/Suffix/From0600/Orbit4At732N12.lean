/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From0600/Orbit4At732N12
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 732 through 743. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At732N12

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code732 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[4, 0, 0, 1, 1].get⟩

private def adj732 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [4, 5, 7], [1, 6], [2, 8, 9], [2, 8, 9], [3, 7], [2, 6], [4, 5], [4, 5]]

private def witness732 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (6, 1), (3, 1), (4, 1), (7, 2), (7, 2)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (5, 1), (2, 1), (3, 1), (6, 2), (6, 2)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 2), (2, 2)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (4, 1), (1, 1), (2, 1), (5, 2), (5, 2)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (2, 3), (3, 1), (2, 1), (1, 1), (1, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 3), (0, 1), (3, 1), (2, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (3, 1), (0, 1), (1, 1), (4, 2), (4, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 2), (3, 2)], #v[(7, 2), (6, 2), (2, 2), (5, 2), (1, 1), (1, 1), (4, 2), (3, 2), (0, 1), (2, 2)], #v[(7, 2), (6, 2), (2, 2), (5, 2), (1, 1), (1, 1), (4, 2), (3, 2), (2, 2), (0, 1)]]

private def scaled732 : Vector Nat 10 := #v[0, 48, 122, 84, 39, 39, 108, 120, 2, 2]

private theorem bfs732 : bfsCheck 10 (adjData adj732) (witnessData witness732) = true := Eq.refl true

private theorem scores732 : scoresCheck 10 6 (witnessData witness732) scaled732.toList = true := Eq.refl true

private theorem margin732 : marginCheck 10 (adjData adj732) scaled732.toList = true := Eq.refl true

private def vertices732 : Vector code732.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code732.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code732.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code732.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code732.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code732.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code732.extra 4))⟩]

private def edges732 : List (code732.Vertex × code732.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code732.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code732.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code732.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code732.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code732.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code732.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code732.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code732.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code732.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code732.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code732.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code732.extra 4))⟩, Sum.inl 3)]

private theorem increasing732 : MostafaCompact.increasing (vertices732.toList.map (vertexKey code732)) = true := Eq.refl true

private theorem verticesChecked732 : (letI := codeOrder code732; vertexVector code732.Vertex) = vertices732 :=
  vertexVector_of_increasing code732 vertices732 increasing732

private theorem edgesChecked732 : ((orderedEdges code732) == edges732) = true := Eq.refl true

private theorem adjRaw732 : ((predecessorsFrom code732 vertices732 edges732).toList == adj732.toList) = true := Eq.refl true

private theorem adjChecked732 : (letI := codeOrder code732; indexedPredecessors code732.graph) = adj732 := by
  rw [← predecessorsFrom_eq, verticesChecked732, beq_iff_eq.mp edgesChecked732]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw732)

private theorem serial732 : serialCode code732 = [20, 288, 304, 561, 561] := Eq.refl [20, 288, 304, 561, 561]

private theorem decoded732 : decodeKey 4 [20, 288, 304, 561, 561] = some code732 := by
  rw [← serial732]
  exact decodeKey_serial code732 (by decide) (by decide +kernel)

private def code733 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[4, 0, 1, 0, 1].get⟩

private def adj733 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [4, 7, 8], [1, 6], [2, 5, 9], [4, 7, 9], [3, 8], [2, 5], [2, 6], [4, 5]]

private def witness733 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (7, 2), (3, 1), (6, 1), (4, 1), (7, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (6, 2), (2, 1), (5, 1), (3, 1), (6, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 2), (2, 1), (1, 1), (1, 1), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (5, 2), (1, 1), (4, 1), (2, 1), (5, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (1, 1), (3, 1), (2, 2), (2, 1), (1, 1)], #v[(7, 2), (6, 2), (2, 2), (5, 2), (1, 1), (0, 1), (4, 2), (1, 1), (3, 2), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 2), (0, 1), (3, 1), (1, 1), (4, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 2), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (1, 1), (2, 1), (0, 1), (3, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (1, 1), (4, 1), (2, 1), (3, 1), (0, 1)]]

private def scaled733 : Vector Nat 10 := #v[0, 16, 41, 28, 18, 3, 36, 6, 40, 0]

private theorem bfs733 : bfsCheck 10 (adjData adj733) (witnessData witness733) = true := Eq.refl true

private theorem scores733 : scoresCheck 10 2 (witnessData witness733) scaled733.toList = true := Eq.refl true

private theorem margin733 : marginCheck 10 (adjData adj733) scaled733.toList = true := Eq.refl true

private def vertices733 : Vector code733.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code733.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code733.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code733.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code733.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code733.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code733.extra 4))⟩]

private def edges733 : List (code733.Vertex × code733.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code733.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code733.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code733.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code733.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code733.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code733.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code733.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code733.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code733.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code733.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code733.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code733.extra 4))⟩, Sum.inl 3)]

private theorem increasing733 : MostafaCompact.increasing (vertices733.toList.map (vertexKey code733)) = true := Eq.refl true

private theorem verticesChecked733 : (letI := codeOrder code733; vertexVector code733.Vertex) = vertices733 :=
  vertexVector_of_increasing code733 vertices733 increasing733

private theorem edgesChecked733 : ((orderedEdges code733) == edges733) = true := Eq.refl true

private theorem adjRaw733 : ((predecessorsFrom code733 vertices733 edges733).toList == adj733.toList) = true := Eq.refl true

private theorem adjChecked733 : (letI := codeOrder code733; indexedPredecessors code733.graph) = adj733 := by
  rw [← predecessorsFrom_eq, verticesChecked733, beq_iff_eq.mp edgesChecked733]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw733)

private theorem serial733 : serialCode code733 = [20, 288, 305, 560, 561] := Eq.refl [20, 288, 305, 560, 561]

private theorem decoded733 : decodeKey 4 [20, 288, 305, 560, 561] = some code733 := by
  rw [← serial733]
  exact decodeKey_serial code733 (by decide) (by decide +kernel)

private def code734 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[5, 0, 0, 0, 1].get⟩

private def adj734 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [4, 5, 8], [1, 6], [2, 5, 9], [2, 4, 9], [3, 7], [6, 8], [2, 7], [4, 5]]

private def witness734 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (7, 1), (7, 1), (3, 1), (4, 1), (5, 1), (8, 2)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (6, 1), (6, 1), (2, 1), (3, 1), (4, 1), (7, 2)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (1, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 2)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (5, 1), (5, 1), (1, 1), (2, 1), (3, 1), (6, 2)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (0, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (1, 1), (0, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (4, 1), (0, 1), (1, 1), (2, 1), (5, 2)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (4, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 2)], #v[(8, 2), (7, 2), (2, 2), (6, 2), (1, 1), (1, 1), (5, 2), (4, 2), (3, 2), (0, 1)]]

private def scaled734 : Vector Nat 10 := #v[0, 16, 36, 28, 7, 7, 36, 40, 40, 0]

private theorem bfs734 : bfsCheck 10 (adjData adj734) (witnessData witness734) = true := Eq.refl true

private theorem scores734 : scoresCheck 10 2 (witnessData witness734) scaled734.toList = true := Eq.refl true

private theorem margin734 : marginCheck 10 (adjData adj734) scaled734.toList = true := Eq.refl true

private def vertices734 : Vector code734.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code734.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code734.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code734.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code734.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code734.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code734.extra 4))⟩]

private def edges734 : List (code734.Vertex × code734.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code734.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code734.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code734.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code734.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code734.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code734.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code734.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code734.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code734.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code734.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code734.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code734.extra 4))⟩, Sum.inl 3)]

private theorem increasing734 : MostafaCompact.increasing (vertices734.toList.map (vertexKey code734)) = true := Eq.refl true

private theorem verticesChecked734 : (letI := codeOrder code734; vertexVector code734.Vertex) = vertices734 :=
  vertexVector_of_increasing code734 vertices734 increasing734

private theorem edgesChecked734 : ((orderedEdges code734) == edges734) = true := Eq.refl true

private theorem adjRaw734 : ((predecessorsFrom code734 vertices734 edges734).toList == adj734.toList) = true := Eq.refl true

private theorem adjChecked734 : (letI := codeOrder code734; indexedPredecessors code734.graph) = adj734 := by
  rw [← predecessorsFrom_eq, verticesChecked734, beq_iff_eq.mp edgesChecked734]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw734)

private theorem serial734 : serialCode code734 = [21, 288, 304, 560, 561] := Eq.refl [21, 288, 304, 560, 561]

private theorem decoded734 : decodeKey 4 [21, 288, 304, 560, 561] = some code734 := by
  rw [← serial734]
  exact decodeKey_serial code734 (by decide) (by decide +kernel)

private def code735 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 0, 0, 7].get⟩

private def adj735 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2, 3], [1, 3, 4], [1, 2, 10], [2, 5], [4, 6], [5, 7], [6, 8], [7, 9], [8, 10], [3, 9]]

private def witness735 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(6, 2), (5, 2), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (4, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled735 : Vector Nat 11 := #v[0, 18, 26, 26, 22, 18, 14, 12, 14, 18, 22]

private theorem bfs735 : bfsCheck 11 (adjData adj735) (witnessData witness735) = true := Eq.refl true

private theorem scores735 : scoresCheck 11 2 (witnessData witness735) scaled735.toList = true := Eq.refl true

private theorem margin735 : marginCheck 11 (adjData adj735) scaled735.toList = true := Eq.refl true

private def vertices735 : Vector code735.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code735.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code735.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code735.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code735.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code735.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code735.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code735.extra 4))⟩]

private def edges735 : List (code735.Vertex × code735.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code735.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code735.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code735.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code735.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code735.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code735.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code735.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code735.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code735.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code735.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code735.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code735.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code735.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code735.extra 4))⟩, Sum.inl 3)]

private theorem increasing735 : MostafaCompact.increasing (vertices735.toList.map (vertexKey code735)) = true := Eq.refl true

private theorem verticesChecked735 : (letI := codeOrder code735; vertexVector code735.Vertex) = vertices735 :=
  vertexVector_of_increasing code735 vertices735 increasing735

private theorem edgesChecked735 : ((orderedEdges code735) == edges735) = true := Eq.refl true

private theorem adjRaw735 : ((predecessorsFrom code735 vertices735 edges735).toList == adj735.toList) = true := Eq.refl true

private theorem adjChecked735 : (letI := codeOrder code735; indexedPredecessors code735.graph) = adj735 := by
  rw [← predecessorsFrom_eq, verticesChecked735, beq_iff_eq.mp edgesChecked735]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw735)

private theorem serial735 : serialCode code735 = [16, 288, 304, 560, 567] := Eq.refl [16, 288, 304, 560, 567]

private theorem decoded735 : decodeKey 4 [16, 288, 304, 560, 567] = some code735 := by
  rw [← serial735]
  exact decodeKey_serial code735 (by decide) (by decide +kernel)

private def code736 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 0, 1, 6].get⟩

private def adj736 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2, 3], [1, 4, 5], [1, 4, 10], [2, 3], [2, 6], [5, 7], [6, 8], [7, 9], [8, 10], [3, 9]]

private def witness736 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (2, 1), (3, 2), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (1, 1), (2, 2), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 2), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 2), (3, 2)], #v[(2, 1), (1, 1), (2, 2), (0, 1), (1, 1), (3, 2), (4, 2), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 2), (2, 2), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 2)], #v[(4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (4, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 2), (2, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 2), (1, 1), (2, 1), (4, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled736 : Vector Nat 11 := #v[0, 24, 26, 26, 6, 20, 16, 12, 12, 16, 20]

private theorem bfs736 : bfsCheck 11 (adjData adj736) (witnessData witness736) = true := Eq.refl true

private theorem scores736 : scoresCheck 11 2 (witnessData witness736) scaled736.toList = true := Eq.refl true

private theorem margin736 : marginCheck 11 (adjData adj736) scaled736.toList = true := Eq.refl true

private def vertices736 : Vector code736.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code736.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code736.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code736.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code736.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code736.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code736.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code736.extra 4))⟩]

private def edges736 : List (code736.Vertex × code736.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code736.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code736.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code736.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code736.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code736.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code736.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code736.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code736.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code736.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code736.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code736.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code736.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code736.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code736.extra 4))⟩, Sum.inl 3)]

private theorem increasing736 : MostafaCompact.increasing (vertices736.toList.map (vertexKey code736)) = true := Eq.refl true

private theorem verticesChecked736 : (letI := codeOrder code736; vertexVector code736.Vertex) = vertices736 :=
  vertexVector_of_increasing code736 vertices736 increasing736

private theorem edgesChecked736 : ((orderedEdges code736) == edges736) = true := Eq.refl true

private theorem adjRaw736 : ((predecessorsFrom code736 vertices736 edges736).toList == adj736.toList) = true := Eq.refl true

private theorem adjChecked736 : (letI := codeOrder code736; indexedPredecessors code736.graph) = adj736 := by
  rw [← predecessorsFrom_eq, verticesChecked736, beq_iff_eq.mp edgesChecked736]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw736)

private theorem serial736 : serialCode code736 = [16, 288, 304, 561, 566] := Eq.refl [16, 288, 304, 561, 566]

private theorem decoded736 : decodeKey 4 [16, 288, 304, 561, 566] = some code736 := by
  rw [← serial736]
  exact decodeKey_serial code736 (by decide) (by decide +kernel)

private def code737 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 0, 2, 5].get⟩

private def adj737 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2, 3], [1, 4, 6], [1, 5, 10], [2, 5], [3, 4], [2, 7], [6, 8], [7, 9], [8, 10], [3, 9]]

private def witness737 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 2), (4, 2), (3, 1), (3, 1), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 2), (2, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled737 : Vector Nat 11 := #v[0, 27, 28, 28, 6, 6, 18, 12, 9, 12, 18]

private theorem bfs737 : bfsCheck 11 (adjData adj737) (witnessData witness737) = true := Eq.refl true

private theorem scores737 : scoresCheck 11 2 (witnessData witness737) scaled737.toList = true := Eq.refl true

private theorem margin737 : marginCheck 11 (adjData adj737) scaled737.toList = true := Eq.refl true

private def vertices737 : Vector code737.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code737.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code737.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code737.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code737.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code737.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code737.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code737.extra 4))⟩]

private def edges737 : List (code737.Vertex × code737.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code737.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code737.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code737.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code737.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code737.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code737.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code737.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code737.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code737.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code737.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code737.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code737.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code737.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code737.extra 4))⟩, Sum.inl 3)]

private theorem increasing737 : MostafaCompact.increasing (vertices737.toList.map (vertexKey code737)) = true := Eq.refl true

private theorem verticesChecked737 : (letI := codeOrder code737; vertexVector code737.Vertex) = vertices737 :=
  vertexVector_of_increasing code737 vertices737 increasing737

private theorem edgesChecked737 : ((orderedEdges code737) == edges737) = true := Eq.refl true

private theorem adjRaw737 : ((predecessorsFrom code737 vertices737 edges737).toList == adj737.toList) = true := Eq.refl true

private theorem adjChecked737 : (letI := codeOrder code737; indexedPredecessors code737.graph) = adj737 := by
  rw [← predecessorsFrom_eq, verticesChecked737, beq_iff_eq.mp edgesChecked737]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw737)

private theorem serial737 : serialCode code737 = [16, 288, 304, 562, 565] := Eq.refl [16, 288, 304, 562, 565]

private theorem decoded737 : decodeKey 4 [16, 288, 304, 562, 565] = some code737 := by
  rw [← serial737]
  exact decodeKey_serial code737 (by decide) (by decide +kernel)

private def code738 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 0, 3, 4].get⟩

private def adj738 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2, 3], [1, 4, 7], [1, 6, 10], [2, 5], [4, 6], [3, 5], [2, 8], [7, 9], [8, 10], [3, 9]]

private def witness738 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 2), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 2), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 2)], #v[(4, 2), (3, 2), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 2), (1, 1), (2, 1), (1, 1), (0, 1), (4, 2), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (4, 2), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 2), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled738 : Vector Nat 11 := #v[0, 28, 30, 30, 10, 6, 10, 14, 8, 8, 14]

private theorem bfs738 : bfsCheck 11 (adjData adj738) (witnessData witness738) = true := Eq.refl true

private theorem scores738 : scoresCheck 11 2 (witnessData witness738) scaled738.toList = true := Eq.refl true

private theorem margin738 : marginCheck 11 (adjData adj738) scaled738.toList = true := Eq.refl true

private def vertices738 : Vector code738.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code738.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code738.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code738.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code738.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code738.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code738.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code738.extra 4))⟩]

private def edges738 : List (code738.Vertex × code738.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code738.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code738.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code738.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code738.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code738.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code738.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code738.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code738.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code738.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code738.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code738.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code738.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code738.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code738.extra 4))⟩, Sum.inl 3)]

private theorem increasing738 : MostafaCompact.increasing (vertices738.toList.map (vertexKey code738)) = true := Eq.refl true

private theorem verticesChecked738 : (letI := codeOrder code738; vertexVector code738.Vertex) = vertices738 :=
  vertexVector_of_increasing code738 vertices738 increasing738

private theorem edgesChecked738 : ((orderedEdges code738) == edges738) = true := Eq.refl true

private theorem adjRaw738 : ((predecessorsFrom code738 vertices738 edges738).toList == adj738.toList) = true := Eq.refl true

private theorem adjChecked738 : (letI := codeOrder code738; indexedPredecessors code738.graph) = adj738 := by
  rw [← predecessorsFrom_eq, verticesChecked738, beq_iff_eq.mp edgesChecked738]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw738)

private theorem serial738 : serialCode code738 = [16, 288, 304, 563, 564] := Eq.refl [16, 288, 304, 563, 564]

private theorem decoded738 : decodeKey 4 [16, 288, 304, 563, 564] = some code738 := by
  rw [← serial738]
  exact decodeKey_serial code738 (by decide) (by decide +kernel)

private def code739 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 1, 0, 6].get⟩

private def adj739 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2, 4], [1, 3, 5], [2, 4, 10], [1, 3], [2, 6], [5, 7], [6, 8], [7, 9], [8, 10], [3, 9]]

private def witness739 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 1), (6, 3), (5, 2), (4, 2)], #v[(1, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (4, 1), (5, 3), (4, 2), (3, 2)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 2), (2, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 2), (1, 1), (0, 1), (3, 2), (4, 2), (5, 3), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(5, 1), (4, 1), (3, 1), (4, 2), (5, 3), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 3), (5, 3), (4, 2), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 2), (4, 2), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 2), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled739 : Vector Nat 11 := #v[0, 65, 105, 90, 22, 65, 47, 31, 29, 43, 61]

private theorem bfs739 : bfsCheck 11 (adjData adj739) (witnessData witness739) = true := Eq.refl true

private theorem scores739 : scoresCheck 11 6 (witnessData witness739) scaled739.toList = true := Eq.refl true

private theorem margin739 : marginCheck 11 (adjData adj739) scaled739.toList = true := Eq.refl true

private def vertices739 : Vector code739.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code739.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code739.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code739.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code739.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code739.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code739.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code739.extra 4))⟩]

private def edges739 : List (code739.Vertex × code739.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code739.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code739.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code739.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code739.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code739.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code739.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code739.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code739.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code739.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code739.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code739.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code739.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code739.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code739.extra 4))⟩, Sum.inl 3)]

private theorem increasing739 : MostafaCompact.increasing (vertices739.toList.map (vertexKey code739)) = true := Eq.refl true

private theorem verticesChecked739 : (letI := codeOrder code739; vertexVector code739.Vertex) = vertices739 :=
  vertexVector_of_increasing code739 vertices739 increasing739

private theorem edgesChecked739 : ((orderedEdges code739) == edges739) = true := Eq.refl true

private theorem adjRaw739 : ((predecessorsFrom code739 vertices739 edges739).toList == adj739.toList) = true := Eq.refl true

private theorem adjChecked739 : (letI := codeOrder code739; indexedPredecessors code739.graph) = adj739 := by
  rw [← predecessorsFrom_eq, verticesChecked739, beq_iff_eq.mp edgesChecked739]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw739)

private theorem serial739 : serialCode code739 = [16, 288, 305, 560, 566] := Eq.refl [16, 288, 305, 560, 566]

private theorem decoded739 : decodeKey 4 [16, 288, 305, 560, 566] = some code739 := by
  rw [← serial739]
  exact decodeKey_serial code739 (by decide) (by decide +kernel)

private def code740 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 1, 1, 5].get⟩

private def adj740 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2, 4], [1, 5, 6], [4, 5, 10], [1, 3], [2, 3], [2, 7], [6, 8], [7, 9], [8, 10], [3, 9]]

private def witness740 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(4, 1), (3, 1), (2, 1), (4, 2), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (4, 1), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (4, 2), (2, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled740 : Vector Nat 11 := #v[0, 24, 29, 25, 12, 9, 19, 13, 9, 11, 17]

private theorem bfs740 : bfsCheck 11 (adjData adj740) (witnessData witness740) = true := Eq.refl true

private theorem scores740 : scoresCheck 11 2 (witnessData witness740) scaled740.toList = true := Eq.refl true

private theorem margin740 : marginCheck 11 (adjData adj740) scaled740.toList = true := Eq.refl true

private def vertices740 : Vector code740.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code740.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code740.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code740.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code740.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code740.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code740.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code740.extra 4))⟩]

private def edges740 : List (code740.Vertex × code740.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code740.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code740.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code740.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code740.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code740.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code740.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code740.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code740.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code740.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code740.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code740.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code740.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code740.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code740.extra 4))⟩, Sum.inl 3)]

private theorem increasing740 : MostafaCompact.increasing (vertices740.toList.map (vertexKey code740)) = true := Eq.refl true

private theorem verticesChecked740 : (letI := codeOrder code740; vertexVector code740.Vertex) = vertices740 :=
  vertexVector_of_increasing code740 vertices740 increasing740

private theorem edgesChecked740 : ((orderedEdges code740) == edges740) = true := Eq.refl true

private theorem adjRaw740 : ((predecessorsFrom code740 vertices740 edges740).toList == adj740.toList) = true := Eq.refl true

private theorem adjChecked740 : (letI := codeOrder code740; indexedPredecessors code740.graph) = adj740 := by
  rw [← predecessorsFrom_eq, verticesChecked740, beq_iff_eq.mp edgesChecked740]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw740)

private theorem serial740 : serialCode code740 = [16, 288, 305, 561, 565] := Eq.refl [16, 288, 305, 561, 565]

private theorem decoded740 : decodeKey 4 [16, 288, 305, 561, 565] = some code740 := by
  rw [← serial740]
  exact decodeKey_serial code740 (by decide) (by decide +kernel)

private def code741 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 1, 2, 4].get⟩

private def adj741 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2, 4], [1, 5, 7], [4, 6, 10], [1, 3], [2, 6], [3, 5], [2, 8], [7, 9], [8, 10], [3, 9]]

private def witness741 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 3)], #v[(3, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (1, 1), (4, 3), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 2), (3, 2), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 3), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 2), (4, 2), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (4, 3), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled741 : Vector Nat 11 := #v[0, 79, 88, 76, 43, 28, 25, 47, 31, 28, 41]

private theorem bfs741 : bfsCheck 11 (adjData adj741) (witnessData witness741) = true := Eq.refl true

private theorem scores741 : scoresCheck 11 6 (witnessData witness741) scaled741.toList = true := Eq.refl true

private theorem margin741 : marginCheck 11 (adjData adj741) scaled741.toList = true := Eq.refl true

private def vertices741 : Vector code741.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code741.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code741.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code741.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code741.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code741.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code741.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code741.extra 4))⟩]

private def edges741 : List (code741.Vertex × code741.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code741.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code741.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code741.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code741.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code741.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code741.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code741.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code741.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code741.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code741.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code741.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code741.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code741.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code741.extra 4))⟩, Sum.inl 3)]

private theorem increasing741 : MostafaCompact.increasing (vertices741.toList.map (vertexKey code741)) = true := Eq.refl true

private theorem verticesChecked741 : (letI := codeOrder code741; vertexVector code741.Vertex) = vertices741 :=
  vertexVector_of_increasing code741 vertices741 increasing741

private theorem edgesChecked741 : ((orderedEdges code741) == edges741) = true := Eq.refl true

private theorem adjRaw741 : ((predecessorsFrom code741 vertices741 edges741).toList == adj741.toList) = true := Eq.refl true

private theorem adjChecked741 : (letI := codeOrder code741; indexedPredecessors code741.graph) = adj741 := by
  rw [← predecessorsFrom_eq, verticesChecked741, beq_iff_eq.mp edgesChecked741]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw741)

private theorem serial741 : serialCode code741 = [16, 288, 305, 562, 564] := Eq.refl [16, 288, 305, 562, 564]

private theorem decoded741 : decodeKey 4 [16, 288, 305, 562, 564] = some code741 := by
  rw [← serial741]
  exact decodeKey_serial code741 (by decide) (by decide +kernel)

private def code742 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 1, 3, 3].get⟩

private def adj742 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2, 4], [1, 5, 8], [4, 7, 10], [1, 3], [2, 6], [5, 7], [3, 6], [2, 9], [8, 10], [3, 9]]

private def witness742 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 2), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (3, 1), (1, 1), (2, 1), (4, 2), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled742 : Vector Nat 11 := #v[0, 26, 29, 25, 14, 12, 8, 10, 12, 8, 10]

private theorem bfs742 : bfsCheck 11 (adjData adj742) (witnessData witness742) = true := Eq.refl true

private theorem scores742 : scoresCheck 11 2 (witnessData witness742) scaled742.toList = true := Eq.refl true

private theorem margin742 : marginCheck 11 (adjData adj742) scaled742.toList = true := Eq.refl true

private def vertices742 : Vector code742.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code742.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code742.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code742.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code742.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code742.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code742.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code742.extra 4))⟩]

private def edges742 : List (code742.Vertex × code742.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code742.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code742.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code742.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code742.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code742.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code742.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code742.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code742.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code742.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code742.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code742.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code742.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code742.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code742.extra 4))⟩, Sum.inl 3)]

private theorem increasing742 : MostafaCompact.increasing (vertices742.toList.map (vertexKey code742)) = true := Eq.refl true

private theorem verticesChecked742 : (letI := codeOrder code742; vertexVector code742.Vertex) = vertices742 :=
  vertexVector_of_increasing code742 vertices742 increasing742

private theorem edgesChecked742 : ((orderedEdges code742) == edges742) = true := Eq.refl true

private theorem adjRaw742 : ((predecessorsFrom code742 vertices742 edges742).toList == adj742.toList) = true := Eq.refl true

private theorem adjChecked742 : (letI := codeOrder code742; indexedPredecessors code742.graph) = adj742 := by
  rw [← predecessorsFrom_eq, verticesChecked742, beq_iff_eq.mp edgesChecked742]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw742)

private theorem serial742 : serialCode code742 = [16, 288, 305, 563, 563] := Eq.refl [16, 288, 305, 563, 563]

private theorem decoded742 : decodeKey 4 [16, 288, 305, 563, 563] = some code742 := by
  rw [← serial742]
  exact decodeKey_serial code742 (by decide) (by decide +kernel)

private def code743 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 2, 0, 5].get⟩

private def adj743 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2, 4], [1, 3, 6], [2, 5, 10], [1, 5], [3, 4], [2, 7], [6, 8], [7, 9], [8, 10], [3, 9]]

private def witness743 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled743 : Vector Nat 11 := #v[0, 25, 39, 31, 4, 7, 19, 11, 6, 9, 17]

private theorem bfs743 : bfsCheck 11 (adjData adj743) (witnessData witness743) = true := Eq.refl true

private theorem scores743 : scoresCheck 11 2 (witnessData witness743) scaled743.toList = true := Eq.refl true

private theorem margin743 : marginCheck 11 (adjData adj743) scaled743.toList = true := Eq.refl true

private def vertices743 : Vector code743.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code743.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code743.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code743.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code743.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code743.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code743.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code743.extra 4))⟩]

private def edges743 : List (code743.Vertex × code743.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code743.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code743.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code743.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code743.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code743.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code743.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code743.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code743.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code743.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code743.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code743.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code743.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code743.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code743.extra 4))⟩, Sum.inl 3)]

private theorem increasing743 : MostafaCompact.increasing (vertices743.toList.map (vertexKey code743)) = true := Eq.refl true

private theorem verticesChecked743 : (letI := codeOrder code743; vertexVector code743.Vertex) = vertices743 :=
  vertexVector_of_increasing code743 vertices743 increasing743

private theorem edgesChecked743 : ((orderedEdges code743) == edges743) = true := Eq.refl true

private theorem adjRaw743 : ((predecessorsFrom code743 vertices743 edges743).toList == adj743.toList) = true := Eq.refl true

private theorem adjChecked743 : (letI := codeOrder code743; indexedPredecessors code743.graph) = adj743 := by
  rw [← predecessorsFrom_eq, verticesChecked743, beq_iff_eq.mp edgesChecked743]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw743)

private theorem serial743 : serialCode code743 = [16, 288, 306, 560, 565] := Eq.refl [16, 288, 306, 560, 565]

private theorem decoded743 : decodeKey 4 [16, 288, 306, 560, 565] = some code743 := by
  rw [← serial743]
  exact decodeKey_serial code743 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 732).take 12 = [[20, 288, 304, 561, 561], [20, 288, 305, 560, 561], [21, 288, 304, 560, 561], [16, 288, 304, 560, 567], [16, 288, 304, 561, 566], [16, 288, 304, 562, 565], [16, 288, 304, 563, 564], [16, 288, 305, 560, 566], [16, 288, 305, 561, 565], [16, 288, 305, 562, 564], [16, 288, 305, 563, 563], [16, 288, 306, 560, 565]] :=
  Eq.refl [[20, 288, 304, 561, 561], [20, 288, 305, 560, 561], [21, 288, 304, 560, 561], [16, 288, 304, 560, 567], [16, 288, 304, 561, 566], [16, 288, 304, 562, 565], [16, 288, 304, 563, 564], [16, 288, 305, 560, 566], [16, 288, 305, 561, 565], [16, 288, 305, 562, 564], [16, 288, 305, 563, 563], [16, 288, 306, 560, 565]]

theorem slice732 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 732 12 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded732 (MostafaFinal.strict_of_compact code732 adj732 witness732
    scaled732 6 adjChecked732.symm bfs732 scores732 margin732)
  (scoresOn_cons decoded733 (MostafaFinal.strict_of_compact code733 adj733 witness733
    scaled733 2 adjChecked733.symm bfs733 scores733 margin733)
  (scoresOn_cons decoded734 (MostafaFinal.strict_of_compact code734 adj734 witness734
    scaled734 2 adjChecked734.symm bfs734 scores734 margin734)
  (scoresOn_cons decoded735 (MostafaFinal.strict_of_compact code735 adj735 witness735
    scaled735 2 adjChecked735.symm bfs735 scores735 margin735)
  (scoresOn_cons decoded736 (MostafaFinal.strict_of_compact code736 adj736 witness736
    scaled736 2 adjChecked736.symm bfs736 scores736 margin736)
  (scoresOn_cons decoded737 (MostafaFinal.strict_of_compact code737 adj737 witness737
    scaled737 2 adjChecked737.symm bfs737 scores737 margin737)
  (scoresOn_cons decoded738 (MostafaFinal.strict_of_compact code738 adj738 witness738
    scaled738 2 adjChecked738.symm bfs738 scores738 margin738)
  (scoresOn_cons decoded739 (MostafaFinal.strict_of_compact code739 adj739 witness739
    scaled739 6 adjChecked739.symm bfs739 scores739 margin739)
  (scoresOn_cons decoded740 (MostafaFinal.strict_of_compact code740 adj740 witness740
    scaled740 2 adjChecked740.symm bfs740 scores740 margin740)
  (scoresOn_cons decoded741 (MostafaFinal.strict_of_compact code741 adj741 witness741
    scaled741 6 adjChecked741.symm bfs741 scores741 margin741)
  (scoresOn_cons decoded742 (MostafaFinal.strict_of_compact code742 adj742 witness742
    scaled742 2 adjChecked742.symm bfs742 scores742 margin742)
  (scoresOn_cons decoded743 (MostafaFinal.strict_of_compact code743 adj743 witness743
    scaled743 2 adjChecked743.symm bfs743 scores743 margin743)
  (scoresOn_nil 4)))))))))))))

end Orbit4At732N12
