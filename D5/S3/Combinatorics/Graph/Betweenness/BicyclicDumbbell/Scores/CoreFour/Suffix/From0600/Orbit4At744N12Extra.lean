/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From0600/Orbit4At744N12Extra
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 744 through 755. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At744N12Extra

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code744 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 2, 1, 4].get⟩

private def adj744 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2, 4], [1, 6, 7], [5, 6, 10], [1, 5], [3, 4], [2, 3], [2, 8], [7, 9], [8, 10], [3, 9]]

private def witness744 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 2), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 2)], #v[(1, 1), (0, 1), (1, 1), (3, 2), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 2)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(4, 2), (3, 2), (2, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 2), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 2), (1, 1), (1, 1), (0, 1), (2, 1), (4, 2), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 2), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 2), (4, 2), (3, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled744 : Vector Nat 11 := #v[0, 27, 33, 25, 10, 11, 12, 16, 10, 8, 12]

private theorem bfs744 : bfsCheck 11 (adjData adj744) (witnessData witness744) = true := Eq.refl true

private theorem scores744 : scoresCheck 11 2 (witnessData witness744) scaled744.toList = true := Eq.refl true

private theorem margin744 : marginCheck 11 (adjData adj744) scaled744.toList = true := Eq.refl true

private def vertices744 : Vector code744.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code744.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code744.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code744.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code744.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code744.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code744.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code744.extra 4))⟩]

private def edges744 : List (code744.Vertex × code744.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code744.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code744.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code744.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code744.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code744.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code744.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code744.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code744.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code744.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code744.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code744.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code744.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code744.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code744.extra 4))⟩, Sum.inl 3)]

private theorem increasing744 : MostafaCompact.increasing (vertices744.toList.map (vertexKey code744)) = true := Eq.refl true

private theorem verticesChecked744 : (letI := codeOrder code744; vertexVector code744.Vertex) = vertices744 :=
  vertexVector_of_increasing code744 vertices744 increasing744

private theorem edgesChecked744 : ((orderedEdges code744) == edges744) = true := Eq.refl true

private theorem adjRaw744 : ((predecessorsFrom code744 vertices744 edges744).toList == adj744.toList) = true := Eq.refl true

private theorem adjChecked744 : (letI := codeOrder code744; indexedPredecessors code744.graph) = adj744 := by
  rw [← predecessorsFrom_eq, verticesChecked744, beq_iff_eq.mp edgesChecked744]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw744)

private theorem serial744 : serialCode code744 = [16, 288, 306, 561, 564] := Eq.refl [16, 288, 306, 561, 564]

private theorem decoded744 : decodeKey 4 [16, 288, 306, 561, 564] = some code744 := by
  rw [← serial744]
  exact decodeKey_serial code744 (by decide) (by decide +kernel)

private def code745 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 2, 2, 3].get⟩

private def adj745 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2, 4], [1, 6, 8], [5, 7, 10], [1, 5], [3, 4], [2, 7], [3, 6], [2, 9], [8, 10], [3, 9]]

private def witness745 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 2)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (3, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 2), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (4, 2), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 2), (4, 2), (3, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled745 : Vector Nat 11 := #v[0, 28, 30, 22, 13, 13, 10, 8, 13, 9, 10]

private theorem bfs745 : bfsCheck 11 (adjData adj745) (witnessData witness745) = true := Eq.refl true

private theorem scores745 : scoresCheck 11 2 (witnessData witness745) scaled745.toList = true := Eq.refl true

private theorem margin745 : marginCheck 11 (adjData adj745) scaled745.toList = true := Eq.refl true

private def vertices745 : Vector code745.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code745.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code745.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code745.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code745.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code745.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code745.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code745.extra 4))⟩]

private def edges745 : List (code745.Vertex × code745.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code745.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code745.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code745.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code745.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code745.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code745.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code745.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code745.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code745.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code745.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code745.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code745.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code745.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code745.extra 4))⟩, Sum.inl 3)]

private theorem increasing745 : MostafaCompact.increasing (vertices745.toList.map (vertexKey code745)) = true := Eq.refl true

private theorem verticesChecked745 : (letI := codeOrder code745; vertexVector code745.Vertex) = vertices745 :=
  vertexVector_of_increasing code745 vertices745 increasing745

private theorem edgesChecked745 : ((orderedEdges code745) == edges745) = true := Eq.refl true

private theorem adjRaw745 : ((predecessorsFrom code745 vertices745 edges745).toList == adj745.toList) = true := Eq.refl true

private theorem adjChecked745 : (letI := codeOrder code745; indexedPredecessors code745.graph) = adj745 := by
  rw [← predecessorsFrom_eq, verticesChecked745, beq_iff_eq.mp edgesChecked745]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw745)

private theorem serial745 : serialCode code745 = [16, 288, 306, 562, 563] := Eq.refl [16, 288, 306, 562, 563]

private theorem decoded745 : decodeKey 4 [16, 288, 306, 562, 563] = some code745 := by
  rw [← serial745]
  exact decodeKey_serial code745 (by decide) (by decide +kernel)

private def code746 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 3, 0, 4].get⟩

private def adj746 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2, 4], [1, 3, 7], [2, 6, 10], [1, 5], [4, 6], [3, 5], [2, 8], [7, 9], [8, 10], [3, 9]]

private def witness746 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 3), (4, 2)], #v[(3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1), (4, 2), (5, 3), (4, 1), (3, 1)], #v[(4, 2), (3, 2), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(4, 1), (3, 1), (2, 1), (3, 2), (4, 1), (5, 3), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 2), (4, 2), (3, 2), (2, 1), (5, 3), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled746 : Vector Nat 11 := #v[0, 90, 119, 98, 26, 20, 36, 45, 20, 17, 39]

private theorem bfs746 : bfsCheck 11 (adjData adj746) (witnessData witness746) = true := Eq.refl true

private theorem scores746 : scoresCheck 11 6 (witnessData witness746) scaled746.toList = true := Eq.refl true

private theorem margin746 : marginCheck 11 (adjData adj746) scaled746.toList = true := Eq.refl true

private def vertices746 : Vector code746.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code746.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code746.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code746.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code746.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code746.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code746.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code746.extra 4))⟩]

private def edges746 : List (code746.Vertex × code746.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code746.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code746.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code746.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code746.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code746.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code746.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code746.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code746.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code746.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code746.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code746.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code746.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code746.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code746.extra 4))⟩, Sum.inl 3)]

private theorem increasing746 : MostafaCompact.increasing (vertices746.toList.map (vertexKey code746)) = true := Eq.refl true

private theorem verticesChecked746 : (letI := codeOrder code746; vertexVector code746.Vertex) = vertices746 :=
  vertexVector_of_increasing code746 vertices746 increasing746

private theorem edgesChecked746 : ((orderedEdges code746) == edges746) = true := Eq.refl true

private theorem adjRaw746 : ((predecessorsFrom code746 vertices746 edges746).toList == adj746.toList) = true := Eq.refl true

private theorem adjChecked746 : (letI := codeOrder code746; indexedPredecessors code746.graph) = adj746 := by
  rw [← predecessorsFrom_eq, verticesChecked746, beq_iff_eq.mp edgesChecked746]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw746)

private theorem serial746 : serialCode code746 = [16, 288, 307, 560, 564] := Eq.refl [16, 288, 307, 560, 564]

private theorem decoded746 : decodeKey 4 [16, 288, 307, 560, 564] = some code746 := by
  rw [← serial746]
  exact decodeKey_serial code746 (by decide) (by decide +kernel)

private def code747 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 3, 1, 3].get⟩

private def adj747 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2, 4], [1, 7, 8], [6, 7, 10], [1, 5], [4, 6], [3, 5], [2, 3], [2, 9], [8, 10], [3, 9]]

private def witness747 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (3, 1), (4, 1), (5, 2)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 2)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 2)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (3, 1), (4, 1), (4, 2), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (4, 1), (3, 1), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled747 : Vector Nat 11 := #v[0, 30, 33, 24, 12, 10, 12, 13, 12, 7, 9]

private theorem bfs747 : bfsCheck 11 (adjData adj747) (witnessData witness747) = true := Eq.refl true

private theorem scores747 : scoresCheck 11 2 (witnessData witness747) scaled747.toList = true := Eq.refl true

private theorem margin747 : marginCheck 11 (adjData adj747) scaled747.toList = true := Eq.refl true

private def vertices747 : Vector code747.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code747.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code747.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code747.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code747.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code747.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code747.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code747.extra 4))⟩]

private def edges747 : List (code747.Vertex × code747.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code747.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code747.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code747.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code747.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code747.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code747.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code747.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code747.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code747.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code747.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code747.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code747.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code747.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code747.extra 4))⟩, Sum.inl 3)]

private theorem increasing747 : MostafaCompact.increasing (vertices747.toList.map (vertexKey code747)) = true := Eq.refl true

private theorem verticesChecked747 : (letI := codeOrder code747; vertexVector code747.Vertex) = vertices747 :=
  vertexVector_of_increasing code747 vertices747 increasing747

private theorem edgesChecked747 : ((orderedEdges code747) == edges747) = true := Eq.refl true

private theorem adjRaw747 : ((predecessorsFrom code747 vertices747 edges747).toList == adj747.toList) = true := Eq.refl true

private theorem adjChecked747 : (letI := codeOrder code747; indexedPredecessors code747.graph) = adj747 := by
  rw [← predecessorsFrom_eq, verticesChecked747, beq_iff_eq.mp edgesChecked747]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw747)

private theorem serial747 : serialCode code747 = [16, 288, 307, 561, 563] := Eq.refl [16, 288, 307, 561, 563]

private theorem decoded747 : decodeKey 4 [16, 288, 307, 561, 563] = some code747 := by
  rw [← serial747]
  exact decodeKey_serial code747 (by decide) (by decide +kernel)

private def code748 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 3, 2, 2].get⟩

private def adj748 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2, 4], [1, 7, 9], [6, 8, 10], [1, 5], [4, 6], [3, 5], [2, 8], [3, 7], [2, 10], [3, 9]]

private def witness748 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (5, 3), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (3, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 3), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (2, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (3, 1), (4, 3), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(5, 3), (4, 3), (3, 2), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 2)], #v[(3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 2), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (4, 3), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled748 : Vector Nat 11 := #v[0, 92, 92, 64, 42, 36, 40, 33, 27, 33, 27]

private theorem bfs748 : bfsCheck 11 (adjData adj748) (witnessData witness748) = true := Eq.refl true

private theorem scores748 : scoresCheck 11 6 (witnessData witness748) scaled748.toList = true := Eq.refl true

private theorem margin748 : marginCheck 11 (adjData adj748) scaled748.toList = true := Eq.refl true

private def vertices748 : Vector code748.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code748.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code748.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code748.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code748.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code748.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code748.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code748.extra 4))⟩]

private def edges748 : List (code748.Vertex × code748.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code748.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code748.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code748.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code748.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code748.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code748.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code748.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code748.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code748.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code748.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code748.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code748.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code748.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code748.extra 4))⟩, Sum.inl 3)]

private theorem increasing748 : MostafaCompact.increasing (vertices748.toList.map (vertexKey code748)) = true := Eq.refl true

private theorem verticesChecked748 : (letI := codeOrder code748; vertexVector code748.Vertex) = vertices748 :=
  vertexVector_of_increasing code748 vertices748 increasing748

private theorem edgesChecked748 : ((orderedEdges code748) == edges748) = true := Eq.refl true

private theorem adjRaw748 : ((predecessorsFrom code748 vertices748 edges748).toList == adj748.toList) = true := Eq.refl true

private theorem adjChecked748 : (letI := codeOrder code748; indexedPredecessors code748.graph) = adj748 := by
  rw [← predecessorsFrom_eq, verticesChecked748, beq_iff_eq.mp edgesChecked748]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw748)

private theorem serial748 : serialCode code748 = [16, 288, 307, 562, 562] := Eq.refl [16, 288, 307, 562, 562]

private theorem decoded748 : decodeKey 4 [16, 288, 307, 562, 562] = some code748 := by
  rw [← serial748]
  exact decodeKey_serial code748 (by decide) (by decide +kernel)

private def code749 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 4, 0, 3].get⟩

private def adj749 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2, 4], [1, 3, 8], [2, 7, 10], [1, 5], [4, 6], [5, 7], [3, 6], [2, 9], [8, 10], [3, 9]]

private def witness749 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled749 : Vector Nat 11 := #v[0, 33, 37, 31, 13, 8, 9, 15, 9, 2, 7]

private theorem bfs749 : bfsCheck 11 (adjData adj749) (witnessData witness749) = true := Eq.refl true

private theorem scores749 : scoresCheck 11 2 (witnessData witness749) scaled749.toList = true := Eq.refl true

private theorem margin749 : marginCheck 11 (adjData adj749) scaled749.toList = true := Eq.refl true

private def vertices749 : Vector code749.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code749.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code749.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code749.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code749.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code749.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code749.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code749.extra 4))⟩]

private def edges749 : List (code749.Vertex × code749.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code749.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code749.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code749.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code749.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code749.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code749.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code749.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code749.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code749.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code749.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code749.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code749.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code749.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code749.extra 4))⟩, Sum.inl 3)]

private theorem increasing749 : MostafaCompact.increasing (vertices749.toList.map (vertexKey code749)) = true := Eq.refl true

private theorem verticesChecked749 : (letI := codeOrder code749; vertexVector code749.Vertex) = vertices749 :=
  vertexVector_of_increasing code749 vertices749 increasing749

private theorem edgesChecked749 : ((orderedEdges code749) == edges749) = true := Eq.refl true

private theorem adjRaw749 : ((predecessorsFrom code749 vertices749 edges749).toList == adj749.toList) = true := Eq.refl true

private theorem adjChecked749 : (letI := codeOrder code749; indexedPredecessors code749.graph) = adj749 := by
  rw [← predecessorsFrom_eq, verticesChecked749, beq_iff_eq.mp edgesChecked749]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw749)

private theorem serial749 : serialCode code749 = [16, 288, 308, 560, 563] := Eq.refl [16, 288, 308, 560, 563]

private theorem decoded749 : decodeKey 4 [16, 288, 308, 560, 563] = some code749 := by
  rw [← serial749]
  exact decodeKey_serial code749 (by decide) (by decide +kernel)

private def code750 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 4, 1, 2].get⟩

private def adj750 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2, 4], [1, 8, 9], [7, 8, 10], [1, 5], [4, 6], [5, 7], [3, 6], [2, 3], [2, 10], [3, 9]]

private def witness750 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (3, 1), (3, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (2, 1), (2, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (4, 2), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (4, 2), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 2), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (4, 2), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (3, 1)], #v[(5, 2), (4, 2), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled750 : Vector Nat 11 := #v[0, 33, 30, 22, 16, 12, 12, 15, 12, 8, 6]

private theorem bfs750 : bfsCheck 11 (adjData adj750) (witnessData witness750) = true := Eq.refl true

private theorem scores750 : scoresCheck 11 2 (witnessData witness750) scaled750.toList = true := Eq.refl true

private theorem margin750 : marginCheck 11 (adjData adj750) scaled750.toList = true := Eq.refl true

private def vertices750 : Vector code750.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code750.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code750.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code750.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code750.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code750.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code750.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code750.extra 4))⟩]

private def edges750 : List (code750.Vertex × code750.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code750.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code750.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code750.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code750.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code750.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code750.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code750.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code750.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code750.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code750.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code750.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code750.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code750.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code750.extra 4))⟩, Sum.inl 3)]

private theorem increasing750 : MostafaCompact.increasing (vertices750.toList.map (vertexKey code750)) = true := Eq.refl true

private theorem verticesChecked750 : (letI := codeOrder code750; vertexVector code750.Vertex) = vertices750 :=
  vertexVector_of_increasing code750 vertices750 increasing750

private theorem edgesChecked750 : ((orderedEdges code750) == edges750) = true := Eq.refl true

private theorem adjRaw750 : ((predecessorsFrom code750 vertices750 edges750).toList == adj750.toList) = true := Eq.refl true

private theorem adjChecked750 : (letI := codeOrder code750; indexedPredecessors code750.graph) = adj750 := by
  rw [← predecessorsFrom_eq, verticesChecked750, beq_iff_eq.mp edgesChecked750]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw750)

private theorem serial750 : serialCode code750 = [16, 288, 308, 561, 562] := Eq.refl [16, 288, 308, 561, 562]

private theorem decoded750 : decodeKey 4 [16, 288, 308, 561, 562] = some code750 := by
  rw [← serial750]
  exact decodeKey_serial code750 (by decide) (by decide +kernel)

private def code751 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 5, 0, 2].get⟩

private def adj751 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2, 4], [1, 3, 9], [2, 8, 10], [1, 5], [4, 6], [5, 7], [6, 8], [3, 7], [2, 10], [3, 9]]

private def witness751 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (4, 2)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 2)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 2)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 2)], #v[(3, 1), (2, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 3)], #v[(4, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 3), (4, 1)], #v[(5, 2), (4, 2), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 2), (3, 1), (4, 1), (5, 3), (4, 2), (3, 2), (0, 1), (1, 1)], #v[(4, 2), (3, 2), (2, 2), (1, 1), (4, 2), (5, 3), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled751 : Vector Nat 11 := #v[0, 105, 101, 86, 54, 38, 32, 39, 54, 14, 11]

private theorem bfs751 : bfsCheck 11 (adjData adj751) (witnessData witness751) = true := Eq.refl true

private theorem scores751 : scoresCheck 11 6 (witnessData witness751) scaled751.toList = true := Eq.refl true

private theorem margin751 : marginCheck 11 (adjData adj751) scaled751.toList = true := Eq.refl true

private def vertices751 : Vector code751.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code751.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code751.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code751.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code751.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code751.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code751.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code751.extra 4))⟩]

private def edges751 : List (code751.Vertex × code751.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code751.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code751.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code751.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code751.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code751.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code751.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code751.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code751.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code751.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code751.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code751.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code751.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code751.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code751.extra 4))⟩, Sum.inl 3)]

private theorem increasing751 : MostafaCompact.increasing (vertices751.toList.map (vertexKey code751)) = true := Eq.refl true

private theorem verticesChecked751 : (letI := codeOrder code751; vertexVector code751.Vertex) = vertices751 :=
  vertexVector_of_increasing code751 vertices751 increasing751

private theorem edgesChecked751 : ((orderedEdges code751) == edges751) = true := Eq.refl true

private theorem adjRaw751 : ((predecessorsFrom code751 vertices751 edges751).toList == adj751.toList) = true := Eq.refl true

private theorem adjChecked751 : (letI := codeOrder code751; indexedPredecessors code751.graph) = adj751 := by
  rw [← predecessorsFrom_eq, verticesChecked751, beq_iff_eq.mp edgesChecked751]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw751)

private theorem serial751 : serialCode code751 = [16, 288, 309, 560, 562] := Eq.refl [16, 288, 309, 560, 562]

private theorem decoded751 : decodeKey 4 [16, 288, 309, 560, 562] = some code751 := by
  rw [← serial751]
  exact decodeKey_serial code751 (by decide) (by decide +kernel)

private def code752 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 5, 1, 1].get⟩

private def adj752 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2, 4], [1, 8, 10], [8, 9, 10], [1, 5], [4, 6], [5, 7], [6, 9], [2, 3], [3, 7], [2, 3]]

private def witness752 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 2), (2, 1), (3, 1), (4, 1), (5, 1), (3, 1), (5, 2), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 2), (1, 1), (2, 1), (3, 1), (4, 1), (2, 1), (4, 2), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 2), (2, 1), (3, 1), (4, 1), (4, 2), (1, 1), (3, 2), (1, 1)], #v[(4, 2), (3, 2), (2, 2), (0, 1), (4, 2), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (4, 2), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (4, 1)], #v[(4, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (4, 1)], #v[(5, 1), (4, 1), (4, 2), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (0, 1), (2, 1), (2, 2)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 2), (2, 1), (0, 1)]]

private def scaled752 : Vector Nat 11 := #v[0, 34, 27, 21, 20, 16, 14, 14, 8, 16, 8]

private theorem bfs752 : bfsCheck 11 (adjData adj752) (witnessData witness752) = true := Eq.refl true

private theorem scores752 : scoresCheck 11 2 (witnessData witness752) scaled752.toList = true := Eq.refl true

private theorem margin752 : marginCheck 11 (adjData adj752) scaled752.toList = true := Eq.refl true

private def vertices752 : Vector code752.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code752.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code752.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code752.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code752.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code752.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code752.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code752.extra 4))⟩]

private def edges752 : List (code752.Vertex × code752.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code752.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code752.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code752.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code752.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code752.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code752.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code752.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code752.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code752.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code752.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code752.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code752.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code752.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code752.extra 4))⟩, Sum.inl 3)]

private theorem increasing752 : MostafaCompact.increasing (vertices752.toList.map (vertexKey code752)) = true := Eq.refl true

private theorem verticesChecked752 : (letI := codeOrder code752; vertexVector code752.Vertex) = vertices752 :=
  vertexVector_of_increasing code752 vertices752 increasing752

private theorem edgesChecked752 : ((orderedEdges code752) == edges752) = true := Eq.refl true

private theorem adjRaw752 : ((predecessorsFrom code752 vertices752 edges752).toList == adj752.toList) = true := Eq.refl true

private theorem adjChecked752 : (letI := codeOrder code752; indexedPredecessors code752.graph) = adj752 := by
  rw [← predecessorsFrom_eq, verticesChecked752, beq_iff_eq.mp edgesChecked752]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw752)

private theorem serial752 : serialCode code752 = [16, 288, 309, 561, 561] := Eq.refl [16, 288, 309, 561, 561]

private theorem decoded752 : decodeKey 4 [16, 288, 309, 561, 561] = some code752 := by
  rw [← serial752]
  exact decodeKey_serial code752 (by decide) (by decide +kernel)

private def code753 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 6, 0, 1].get⟩

private def adj753 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2, 4], [1, 3, 9], [2, 9, 10], [1, 5], [4, 6], [5, 7], [6, 8], [7, 10], [2, 3], [3, 8]]

private def witness753 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (3, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (2, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (1, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (3, 1)], #v[(5, 1), (4, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (0, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1)]]

private def scaled753 : Vector Nat 11 := #v[0, 35, 27, 23, 21, 17, 14, 13, 15, 0, 19]

private theorem bfs753 : bfsCheck 11 (adjData adj753) (witnessData witness753) = true := Eq.refl true

private theorem scores753 : scoresCheck 11 2 (witnessData witness753) scaled753.toList = true := Eq.refl true

private theorem margin753 : marginCheck 11 (adjData adj753) scaled753.toList = true := Eq.refl true

private def vertices753 : Vector code753.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code753.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code753.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code753.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code753.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code753.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code753.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code753.extra 2))⟩]

private def edges753 : List (code753.Vertex × code753.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code753.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code753.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code753.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code753.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code753.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code753.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code753.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code753.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code753.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code753.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code753.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code753.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code753.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code753.extra 4))⟩, Sum.inl 3)]

private theorem increasing753 : MostafaCompact.increasing (vertices753.toList.map (vertexKey code753)) = true := Eq.refl true

private theorem verticesChecked753 : (letI := codeOrder code753; vertexVector code753.Vertex) = vertices753 :=
  vertexVector_of_increasing code753 vertices753 increasing753

private theorem edgesChecked753 : ((orderedEdges code753) == edges753) = true := Eq.refl true

private theorem adjRaw753 : ((predecessorsFrom code753 vertices753 edges753).toList == adj753.toList) = true := Eq.refl true

private theorem adjChecked753 : (letI := codeOrder code753; indexedPredecessors code753.graph) = adj753 := by
  rw [← predecessorsFrom_eq, verticesChecked753, beq_iff_eq.mp edgesChecked753]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw753)

private theorem serial753 : serialCode code753 = [16, 288, 310, 560, 561] := Eq.refl [16, 288, 310, 560, 561]

private theorem decoded753 : decodeKey 4 [16, 288, 310, 560, 561] = some code753 := by
  rw [← serial753]
  exact decodeKey_serial code753 (by decide) (by decide +kernel)

private def code754 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 1, 0, 5].get⟩

private def adj754 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3, 5], [3, 4, 6], [1, 2], [2, 5, 10], [1, 4], [2, 7], [6, 8], [7, 9], [8, 10], [4, 9]]

private def witness754 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (3, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled754 : Vector Nat 11 := #v[0, 20, 32, 14, 32, 14, 18, 10, 6, 10, 18]

private theorem bfs754 : bfsCheck 11 (adjData adj754) (witnessData witness754) = true := Eq.refl true

private theorem scores754 : scoresCheck 11 2 (witnessData witness754) scaled754.toList = true := Eq.refl true

private theorem margin754 : marginCheck 11 (adjData adj754) scaled754.toList = true := Eq.refl true

private def vertices754 : Vector code754.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code754.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code754.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code754.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code754.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code754.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code754.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code754.extra 4))⟩]

private def edges754 : List (code754.Vertex × code754.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code754.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code754.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code754.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code754.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code754.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code754.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code754.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code754.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code754.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code754.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code754.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code754.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code754.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code754.extra 4))⟩, Sum.inl 3)]

private theorem increasing754 : MostafaCompact.increasing (vertices754.toList.map (vertexKey code754)) = true := Eq.refl true

private theorem verticesChecked754 : (letI := codeOrder code754; vertexVector code754.Vertex) = vertices754 :=
  vertexVector_of_increasing code754 vertices754 increasing754

private theorem edgesChecked754 : ((orderedEdges code754) == edges754) = true := Eq.refl true

private theorem adjRaw754 : ((predecessorsFrom code754 vertices754 edges754).toList == adj754.toList) = true := Eq.refl true

private theorem adjChecked754 : (letI := codeOrder code754; indexedPredecessors code754.graph) = adj754 := by
  rw [← predecessorsFrom_eq, verticesChecked754, beq_iff_eq.mp edgesChecked754]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw754)

private theorem serial754 : serialCode code754 = [16, 289, 305, 560, 565] := Eq.refl [16, 289, 305, 560, 565]

private theorem decoded754 : decodeKey 4 [16, 289, 305, 560, 565] = some code754 := by
  rw [← serial754]
  exact decodeKey_serial code754 (by decide) (by decide +kernel)

private def code755 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 1, 1, 4].get⟩

private def adj755 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3, 5], [3, 6, 7], [1, 2], [5, 6, 10], [1, 4], [2, 4], [2, 8], [7, 9], [8, 10], [4, 9]]

private def witness755 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 2), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 2), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 2)], #v[(3, 1), (2, 1), (2, 1), (3, 2), (0, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1), (4, 2), (4, 1), (3, 1), (2, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (3, 1), (4, 2), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled755 : Vector Nat 11 := #v[0, 24, 28, 16, 28, 16, 10, 14, 8, 8, 14]

private theorem bfs755 : bfsCheck 11 (adjData adj755) (witnessData witness755) = true := Eq.refl true

private theorem scores755 : scoresCheck 11 2 (witnessData witness755) scaled755.toList = true := Eq.refl true

private theorem margin755 : marginCheck 11 (adjData adj755) scaled755.toList = true := Eq.refl true

private def vertices755 : Vector code755.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code755.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code755.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code755.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code755.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code755.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code755.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code755.extra 4))⟩]

private def edges755 : List (code755.Vertex × code755.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code755.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code755.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code755.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code755.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code755.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code755.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code755.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code755.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code755.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code755.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code755.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code755.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code755.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code755.extra 4))⟩, Sum.inl 3)]

private theorem increasing755 : MostafaCompact.increasing (vertices755.toList.map (vertexKey code755)) = true := Eq.refl true

private theorem verticesChecked755 : (letI := codeOrder code755; vertexVector code755.Vertex) = vertices755 :=
  vertexVector_of_increasing code755 vertices755 increasing755

private theorem edgesChecked755 : ((orderedEdges code755) == edges755) = true := Eq.refl true

private theorem adjRaw755 : ((predecessorsFrom code755 vertices755 edges755).toList == adj755.toList) = true := Eq.refl true

private theorem adjChecked755 : (letI := codeOrder code755; indexedPredecessors code755.graph) = adj755 := by
  rw [← predecessorsFrom_eq, verticesChecked755, beq_iff_eq.mp edgesChecked755]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw755)

private theorem serial755 : serialCode code755 = [16, 289, 305, 561, 564] := Eq.refl [16, 289, 305, 561, 564]

private theorem decoded755 : decodeKey 4 [16, 289, 305, 561, 564] = some code755 := by
  rw [← serial755]
  exact decodeKey_serial code755 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 744).take 12 = [[16, 288, 306, 561, 564], [16, 288, 306, 562, 563], [16, 288, 307, 560, 564], [16, 288, 307, 561, 563], [16, 288, 307, 562, 562], [16, 288, 308, 560, 563], [16, 288, 308, 561, 562], [16, 288, 309, 560, 562], [16, 288, 309, 561, 561], [16, 288, 310, 560, 561], [16, 289, 305, 560, 565], [16, 289, 305, 561, 564]] :=
  Eq.refl [[16, 288, 306, 561, 564], [16, 288, 306, 562, 563], [16, 288, 307, 560, 564], [16, 288, 307, 561, 563], [16, 288, 307, 562, 562], [16, 288, 308, 560, 563], [16, 288, 308, 561, 562], [16, 288, 309, 560, 562], [16, 288, 309, 561, 561], [16, 288, 310, 560, 561], [16, 289, 305, 560, 565], [16, 289, 305, 561, 564]]

theorem slice744 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 744 12 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded744 (MostafaFinal.strict_of_compact code744 adj744 witness744
    scaled744 2 adjChecked744.symm bfs744 scores744 margin744)
  (scoresOn_cons decoded745 (MostafaFinal.strict_of_compact code745 adj745 witness745
    scaled745 2 adjChecked745.symm bfs745 scores745 margin745)
  (scoresOn_cons decoded746 (MostafaFinal.strict_of_compact code746 adj746 witness746
    scaled746 6 adjChecked746.symm bfs746 scores746 margin746)
  (scoresOn_cons decoded747 (MostafaFinal.strict_of_compact code747 adj747 witness747
    scaled747 2 adjChecked747.symm bfs747 scores747 margin747)
  (scoresOn_cons decoded748 (MostafaFinal.strict_of_compact code748 adj748 witness748
    scaled748 6 adjChecked748.symm bfs748 scores748 margin748)
  (scoresOn_cons decoded749 (MostafaFinal.strict_of_compact code749 adj749 witness749
    scaled749 2 adjChecked749.symm bfs749 scores749 margin749)
  (scoresOn_cons decoded750 (MostafaFinal.strict_of_compact code750 adj750 witness750
    scaled750 2 adjChecked750.symm bfs750 scores750 margin750)
  (scoresOn_cons decoded751 (MostafaFinal.strict_of_compact code751 adj751 witness751
    scaled751 6 adjChecked751.symm bfs751 scores751 margin751)
  (scoresOn_cons decoded752 (MostafaFinal.strict_of_compact code752 adj752 witness752
    scaled752 2 adjChecked752.symm bfs752 scores752 margin752)
  (scoresOn_cons decoded753 (MostafaFinal.strict_of_compact code753 adj753 witness753
    scaled753 2 adjChecked753.symm bfs753 scores753 margin753)
  (scoresOn_cons decoded754 (MostafaFinal.strict_of_compact code754 adj754 witness754
    scaled754 2 adjChecked754.symm bfs754 scores754 margin754)
  (scoresOn_cons decoded755 (MostafaFinal.strict_of_compact code755 adj755 witness755
    scaled755 2 adjChecked755.symm bfs755 scores755 margin755)
  (scoresOn_nil 4)))))))))))))

end Orbit4At744N12Extra
