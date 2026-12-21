/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From0600/Orbit4At756N12Extra
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 756 through 767. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At756N12Extra

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code756 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 1, 2, 3].get⟩

private def adj756 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3, 5], [3, 6, 8], [1, 2], [5, 7, 10], [1, 4], [2, 7], [4, 6], [2, 9], [8, 10], [4, 9]]

private def witness756 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (4, 1), (4, 1), (5, 2), (4, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (3, 1), (4, 2), (1, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled756 : Vector Nat 11 := #v[0, 26, 26, 17, 26, 17, 8, 8, 11, 8, 11]

private theorem bfs756 : bfsCheck 11 (adjData adj756) (witnessData witness756) = true := Eq.refl true

private theorem scores756 : scoresCheck 11 2 (witnessData witness756) scaled756.toList = true := Eq.refl true

private theorem margin756 : marginCheck 11 (adjData adj756) scaled756.toList = true := Eq.refl true

private def vertices756 : Vector code756.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code756.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code756.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code756.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code756.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code756.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code756.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code756.extra 4))⟩]

private def edges756 : List (code756.Vertex × code756.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code756.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code756.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code756.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code756.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code756.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code756.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code756.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code756.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code756.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code756.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code756.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code756.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code756.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code756.extra 4))⟩, Sum.inl 3)]

private theorem increasing756 : MostafaCompact.increasing (vertices756.toList.map (vertexKey code756)) = true := Eq.refl true

private theorem verticesChecked756 : (letI := codeOrder code756; vertexVector code756.Vertex) = vertices756 :=
  vertexVector_of_increasing code756 vertices756 increasing756

private theorem edgesChecked756 : ((orderedEdges code756) == edges756) = true := Eq.refl true

private theorem adjRaw756 : ((predecessorsFrom code756 vertices756 edges756).toList == adj756.toList) = true := Eq.refl true

private theorem adjChecked756 : (letI := codeOrder code756; indexedPredecessors code756.graph) = adj756 := by
  rw [← predecessorsFrom_eq, verticesChecked756, beq_iff_eq.mp edgesChecked756]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw756)

private theorem serial756 : serialCode code756 = [16, 289, 305, 562, 563] := Eq.refl [16, 289, 305, 562, 563]

private theorem decoded756 : decodeKey 4 [16, 289, 305, 562, 563] = some code756 := by
  rw [← serial756]
  exact decodeKey_serial code756 (by decide) (by decide +kernel)

private def code757 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 2, 0, 4].get⟩

private def adj757 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3, 5], [3, 4, 7], [1, 2], [2, 6, 10], [1, 6], [4, 5], [2, 8], [7, 9], [8, 10], [4, 9]]

private def witness757 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 2), (2, 1), (3, 1), (4, 1), (5, 1), (6, 3), (5, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 2), (1, 1), (2, 1), (3, 1), (4, 1), (5, 3), (4, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 2), (2, 1), (2, 1), (0, 1), (1, 1), (4, 2), (5, 3), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (3, 2), (1, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 2), (5, 3), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 3), (5, 3), (3, 2), (4, 2), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled757 : Vector Nat 11 := #v[0, 71, 108, 64, 96, 31, 44, 44, 19, 17, 40]

private theorem bfs757 : bfsCheck 11 (adjData adj757) (witnessData witness757) = true := Eq.refl true

private theorem scores757 : scoresCheck 11 6 (witnessData witness757) scaled757.toList = true := Eq.refl true

private theorem margin757 : marginCheck 11 (adjData adj757) scaled757.toList = true := Eq.refl true

private def vertices757 : Vector code757.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code757.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code757.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code757.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code757.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code757.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code757.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code757.extra 4))⟩]

private def edges757 : List (code757.Vertex × code757.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code757.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code757.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code757.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code757.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code757.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code757.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code757.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code757.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code757.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code757.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code757.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code757.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code757.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code757.extra 4))⟩, Sum.inl 3)]

private theorem increasing757 : MostafaCompact.increasing (vertices757.toList.map (vertexKey code757)) = true := Eq.refl true

private theorem verticesChecked757 : (letI := codeOrder code757; vertexVector code757.Vertex) = vertices757 :=
  vertexVector_of_increasing code757 vertices757 increasing757

private theorem edgesChecked757 : ((orderedEdges code757) == edges757) = true := Eq.refl true

private theorem adjRaw757 : ((predecessorsFrom code757 vertices757 edges757).toList == adj757.toList) = true := Eq.refl true

private theorem adjChecked757 : (letI := codeOrder code757; indexedPredecessors code757.graph) = adj757 := by
  rw [← predecessorsFrom_eq, verticesChecked757, beq_iff_eq.mp edgesChecked757]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw757)

private theorem serial757 : serialCode code757 = [16, 289, 306, 560, 564] := Eq.refl [16, 289, 306, 560, 564]

private theorem decoded757 : decodeKey 4 [16, 289, 306, 560, 564] = some code757 := by
  rw [← serial757]
  exact decodeKey_serial code757 (by decide) (by decide +kernel)

private def code758 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 2, 1, 3].get⟩

private def adj758 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3, 5], [3, 7, 8], [1, 2], [6, 7, 10], [1, 6], [4, 5], [2, 4], [2, 9], [8, 10], [4, 9]]

private def witness758 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 2)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (1, 1), (1, 1), (0, 1), (2, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 2), (4, 1), (4, 2), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (4, 1), (3, 1), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 2), (4, 2), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled758 : Vector Nat 11 := #v[0, 26, 29, 20, 25, 14, 16, 10, 11, 6, 9]

private theorem bfs758 : bfsCheck 11 (adjData adj758) (witnessData witness758) = true := Eq.refl true

private theorem scores758 : scoresCheck 11 2 (witnessData witness758) scaled758.toList = true := Eq.refl true

private theorem margin758 : marginCheck 11 (adjData adj758) scaled758.toList = true := Eq.refl true

private def vertices758 : Vector code758.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code758.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code758.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code758.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code758.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code758.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code758.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code758.extra 4))⟩]

private def edges758 : List (code758.Vertex × code758.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code758.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code758.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code758.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code758.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code758.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code758.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code758.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code758.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code758.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code758.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code758.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code758.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code758.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code758.extra 4))⟩, Sum.inl 3)]

private theorem increasing758 : MostafaCompact.increasing (vertices758.toList.map (vertexKey code758)) = true := Eq.refl true

private theorem verticesChecked758 : (letI := codeOrder code758; vertexVector code758.Vertex) = vertices758 :=
  vertexVector_of_increasing code758 vertices758 increasing758

private theorem edgesChecked758 : ((orderedEdges code758) == edges758) = true := Eq.refl true

private theorem adjRaw758 : ((predecessorsFrom code758 vertices758 edges758).toList == adj758.toList) = true := Eq.refl true

private theorem adjChecked758 : (letI := codeOrder code758; indexedPredecessors code758.graph) = adj758 := by
  rw [← predecessorsFrom_eq, verticesChecked758, beq_iff_eq.mp edgesChecked758]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw758)

private theorem serial758 : serialCode code758 = [16, 289, 306, 561, 563] := Eq.refl [16, 289, 306, 561, 563]

private theorem decoded758 : decodeKey 4 [16, 289, 306, 561, 563] = some code758 := by
  rw [← serial758]
  exact decodeKey_serial code758 (by decide) (by decide +kernel)

private def code759 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 2, 2, 2].get⟩

private def adj759 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3, 5], [3, 7, 9], [1, 2], [6, 8, 10], [1, 6], [4, 5], [2, 8], [4, 7], [2, 10], [4, 9]]

private def witness759 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (3, 2), (3, 1), (4, 3), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 3), (2, 1), (3, 1), (2, 1), (3, 1), (2, 1), (3, 1)], #v[(4, 1), (3, 1), (3, 2), (4, 3), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (4, 2), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (4, 3), (3, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 2), (3, 1), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled759 : Vector Nat 11 := #v[0, 82, 82, 62, 70, 46, 50, 28, 25, 28, 25]

private theorem bfs759 : bfsCheck 11 (adjData adj759) (witnessData witness759) = true := Eq.refl true

private theorem scores759 : scoresCheck 11 6 (witnessData witness759) scaled759.toList = true := Eq.refl true

private theorem margin759 : marginCheck 11 (adjData adj759) scaled759.toList = true := Eq.refl true

private def vertices759 : Vector code759.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code759.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code759.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code759.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code759.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code759.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code759.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code759.extra 4))⟩]

private def edges759 : List (code759.Vertex × code759.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code759.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code759.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code759.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code759.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code759.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code759.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code759.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code759.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code759.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code759.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code759.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code759.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code759.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code759.extra 4))⟩, Sum.inl 3)]

private theorem increasing759 : MostafaCompact.increasing (vertices759.toList.map (vertexKey code759)) = true := Eq.refl true

private theorem verticesChecked759 : (letI := codeOrder code759; vertexVector code759.Vertex) = vertices759 :=
  vertexVector_of_increasing code759 vertices759 increasing759

private theorem edgesChecked759 : ((orderedEdges code759) == edges759) = true := Eq.refl true

private theorem adjRaw759 : ((predecessorsFrom code759 vertices759 edges759).toList == adj759.toList) = true := Eq.refl true

private theorem adjChecked759 : (letI := codeOrder code759; indexedPredecessors code759.graph) = adj759 := by
  rw [← predecessorsFrom_eq, verticesChecked759, beq_iff_eq.mp edgesChecked759]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw759)

private theorem serial759 : serialCode code759 = [16, 289, 306, 562, 562] := Eq.refl [16, 289, 306, 562, 562]

private theorem decoded759 : decodeKey 4 [16, 289, 306, 562, 562] = some code759 := by
  rw [← serial759]
  exact decodeKey_serial code759 (by decide) (by decide +kernel)

private def code760 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 3, 0, 3].get⟩

private def adj760 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3, 5], [3, 4, 8], [1, 2], [2, 7, 10], [1, 6], [5, 7], [4, 6], [2, 9], [8, 10], [4, 9]]

private def witness760 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled760 : Vector Nat 11 := #v[0, 27, 35, 25, 29, 10, 11, 15, 9, 2, 7]

private theorem bfs760 : bfsCheck 11 (adjData adj760) (witnessData witness760) = true := Eq.refl true

private theorem scores760 : scoresCheck 11 2 (witnessData witness760) scaled760.toList = true := Eq.refl true

private theorem margin760 : marginCheck 11 (adjData adj760) scaled760.toList = true := Eq.refl true

private def vertices760 : Vector code760.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code760.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code760.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code760.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code760.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code760.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code760.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code760.extra 4))⟩]

private def edges760 : List (code760.Vertex × code760.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code760.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code760.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code760.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code760.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code760.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code760.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code760.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code760.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code760.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code760.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code760.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code760.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code760.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code760.extra 4))⟩, Sum.inl 3)]

private theorem increasing760 : MostafaCompact.increasing (vertices760.toList.map (vertexKey code760)) = true := Eq.refl true

private theorem verticesChecked760 : (letI := codeOrder code760; vertexVector code760.Vertex) = vertices760 :=
  vertexVector_of_increasing code760 vertices760 increasing760

private theorem edgesChecked760 : ((orderedEdges code760) == edges760) = true := Eq.refl true

private theorem adjRaw760 : ((predecessorsFrom code760 vertices760 edges760).toList == adj760.toList) = true := Eq.refl true

private theorem adjChecked760 : (letI := codeOrder code760; indexedPredecessors code760.graph) = adj760 := by
  rw [← predecessorsFrom_eq, verticesChecked760, beq_iff_eq.mp edgesChecked760]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw760)

private theorem serial760 : serialCode code760 = [16, 289, 307, 560, 563] := Eq.refl [16, 289, 307, 560, 563]

private theorem decoded760 : decodeKey 4 [16, 289, 307, 560, 563] = some code760 := by
  rw [← serial760]
  exact decodeKey_serial code760 (by decide) (by decide +kernel)

private def code761 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 3, 1, 2].get⟩

private def adj761 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3, 5], [3, 8, 9], [1, 2], [7, 8, 10], [1, 6], [5, 7], [4, 6], [2, 4], [2, 10], [4, 9]]

private def witness761 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 2), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 2), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (1, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (4, 2), (2, 1), (2, 1), (3, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (0, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 2), (4, 1), (4, 1)], #v[(3, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (3, 1), (4, 2), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled761 : Vector Nat 11 := #v[0, 29, 28, 24, 21, 14, 14, 16, 10, 8, 6]

private theorem bfs761 : bfsCheck 11 (adjData adj761) (witnessData witness761) = true := Eq.refl true

private theorem scores761 : scoresCheck 11 2 (witnessData witness761) scaled761.toList = true := Eq.refl true

private theorem margin761 : marginCheck 11 (adjData adj761) scaled761.toList = true := Eq.refl true

private def vertices761 : Vector code761.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code761.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code761.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code761.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code761.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code761.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code761.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code761.extra 4))⟩]

private def edges761 : List (code761.Vertex × code761.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code761.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code761.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code761.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code761.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code761.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code761.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code761.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code761.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code761.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code761.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code761.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code761.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code761.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code761.extra 4))⟩, Sum.inl 3)]

private theorem increasing761 : MostafaCompact.increasing (vertices761.toList.map (vertexKey code761)) = true := Eq.refl true

private theorem verticesChecked761 : (letI := codeOrder code761; vertexVector code761.Vertex) = vertices761 :=
  vertexVector_of_increasing code761 vertices761 increasing761

private theorem edgesChecked761 : ((orderedEdges code761) == edges761) = true := Eq.refl true

private theorem adjRaw761 : ((predecessorsFrom code761 vertices761 edges761).toList == adj761.toList) = true := Eq.refl true

private theorem adjChecked761 : (letI := codeOrder code761; indexedPredecessors code761.graph) = adj761 := by
  rw [← predecessorsFrom_eq, verticesChecked761, beq_iff_eq.mp edgesChecked761]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw761)

private theorem serial761 : serialCode code761 = [16, 289, 307, 561, 562] := Eq.refl [16, 289, 307, 561, 562]

private theorem decoded761 : decodeKey 4 [16, 289, 307, 561, 562] = some code761 := by
  rw [← serial761]
  exact decodeKey_serial code761 (by decide) (by decide +kernel)

private def code762 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 4, 0, 2].get⟩

private def adj762 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3, 5], [3, 4, 9], [1, 2], [2, 8, 10], [1, 6], [5, 7], [6, 8], [4, 7], [2, 10], [4, 9]]

private def witness762 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (4, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 3)], #v[(3, 1), (2, 1), (4, 2), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 3), (4, 1)], #v[(4, 1), (3, 1), (3, 1), (4, 2), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 2), (3, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 2), (4, 1), (5, 3), (4, 2), (3, 2), (0, 1), (1, 1)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (1, 1), (5, 3), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled762 : Vector Nat 11 := #v[0, 93, 95, 78, 80, 44, 38, 42, 51, 14, 11]

private theorem bfs762 : bfsCheck 11 (adjData adj762) (witnessData witness762) = true := Eq.refl true

private theorem scores762 : scoresCheck 11 6 (witnessData witness762) scaled762.toList = true := Eq.refl true

private theorem margin762 : marginCheck 11 (adjData adj762) scaled762.toList = true := Eq.refl true

private def vertices762 : Vector code762.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code762.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code762.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code762.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code762.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code762.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code762.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code762.extra 4))⟩]

private def edges762 : List (code762.Vertex × code762.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code762.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code762.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code762.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code762.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code762.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code762.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code762.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code762.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code762.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code762.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code762.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code762.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code762.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code762.extra 4))⟩, Sum.inl 3)]

private theorem increasing762 : MostafaCompact.increasing (vertices762.toList.map (vertexKey code762)) = true := Eq.refl true

private theorem verticesChecked762 : (letI := codeOrder code762; vertexVector code762.Vertex) = vertices762 :=
  vertexVector_of_increasing code762 vertices762 increasing762

private theorem edgesChecked762 : ((orderedEdges code762) == edges762) = true := Eq.refl true

private theorem adjRaw762 : ((predecessorsFrom code762 vertices762 edges762).toList == adj762.toList) = true := Eq.refl true

private theorem adjChecked762 : (letI := codeOrder code762; indexedPredecessors code762.graph) = adj762 := by
  rw [← predecessorsFrom_eq, verticesChecked762, beq_iff_eq.mp edgesChecked762]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw762)

private theorem serial762 : serialCode code762 = [16, 289, 308, 560, 562] := Eq.refl [16, 289, 308, 560, 562]

private theorem decoded762 : decodeKey 4 [16, 289, 308, 560, 562] = some code762 := by
  rw [← serial762]
  exact decodeKey_serial code762 (by decide) (by decide +kernel)

private def code763 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 4, 1, 1].get⟩

private def adj763 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3, 5], [3, 9, 10], [1, 2], [8, 9, 10], [1, 6], [5, 7], [6, 8], [4, 7], [2, 4], [2, 4]]

private def witness763 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 2), (2, 1), (3, 1), (4, 1), (5, 1), (4, 1), (4, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 2), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (3, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 2), (3, 1), (4, 1), (4, 2), (3, 2), (1, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (3, 1), (4, 1), (4, 2), (2, 1), (2, 1)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (0, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (4, 2), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 2), (4, 2), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (0, 1), (2, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (2, 2), (0, 1)]]

private def scaled763 : Vector Nat 11 := #v[0, 32, 25, 24, 19, 18, 16, 16, 16, 7, 7]

private theorem bfs763 : bfsCheck 11 (adjData adj763) (witnessData witness763) = true := Eq.refl true

private theorem scores763 : scoresCheck 11 2 (witnessData witness763) scaled763.toList = true := Eq.refl true

private theorem margin763 : marginCheck 11 (adjData adj763) scaled763.toList = true := Eq.refl true

private def vertices763 : Vector code763.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code763.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code763.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code763.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code763.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code763.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code763.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code763.extra 4))⟩]

private def edges763 : List (code763.Vertex × code763.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code763.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code763.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code763.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code763.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code763.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code763.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code763.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code763.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code763.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code763.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code763.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code763.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code763.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code763.extra 4))⟩, Sum.inl 3)]

private theorem increasing763 : MostafaCompact.increasing (vertices763.toList.map (vertexKey code763)) = true := Eq.refl true

private theorem verticesChecked763 : (letI := codeOrder code763; vertexVector code763.Vertex) = vertices763 :=
  vertexVector_of_increasing code763 vertices763 increasing763

private theorem edgesChecked763 : ((orderedEdges code763) == edges763) = true := Eq.refl true

private theorem adjRaw763 : ((predecessorsFrom code763 vertices763 edges763).toList == adj763.toList) = true := Eq.refl true

private theorem adjChecked763 : (letI := codeOrder code763; indexedPredecessors code763.graph) = adj763 := by
  rw [← predecessorsFrom_eq, verticesChecked763, beq_iff_eq.mp edgesChecked763]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw763)

private theorem serial763 : serialCode code763 = [16, 289, 308, 561, 561] := Eq.refl [16, 289, 308, 561, 561]

private theorem decoded763 : decodeKey 4 [16, 289, 308, 561, 561] = some code763 := by
  rw [← serial763]
  exact decodeKey_serial code763 (by decide) (by decide +kernel)

private def code764 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 5, 0, 1].get⟩

private def adj764 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3, 5], [3, 4, 10], [1, 2], [2, 9, 10], [1, 6], [5, 7], [6, 8], [7, 9], [4, 8], [2, 4]]

private def witness764 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 2)], #v[(4, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (0, 1)]]

private def scaled764 : Vector Nat 11 := #v[0, 33, 25, 25, 21, 19, 16, 15, 15, 17, 0]

private theorem bfs764 : bfsCheck 11 (adjData adj764) (witnessData witness764) = true := Eq.refl true

private theorem scores764 : scoresCheck 11 2 (witnessData witness764) scaled764.toList = true := Eq.refl true

private theorem margin764 : marginCheck 11 (adjData adj764) scaled764.toList = true := Eq.refl true

private def vertices764 : Vector code764.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code764.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code764.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code764.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code764.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code764.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code764.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code764.extra 4))⟩]

private def edges764 : List (code764.Vertex × code764.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code764.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code764.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code764.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code764.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code764.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code764.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code764.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code764.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code764.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code764.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code764.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code764.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code764.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code764.extra 4))⟩, Sum.inl 3)]

private theorem increasing764 : MostafaCompact.increasing (vertices764.toList.map (vertexKey code764)) = true := Eq.refl true

private theorem verticesChecked764 : (letI := codeOrder code764; vertexVector code764.Vertex) = vertices764 :=
  vertexVector_of_increasing code764 vertices764 increasing764

private theorem edgesChecked764 : ((orderedEdges code764) == edges764) = true := Eq.refl true

private theorem adjRaw764 : ((predecessorsFrom code764 vertices764 edges764).toList == adj764.toList) = true := Eq.refl true

private theorem adjChecked764 : (letI := codeOrder code764; indexedPredecessors code764.graph) = adj764 := by
  rw [← predecessorsFrom_eq, verticesChecked764, beq_iff_eq.mp edgesChecked764]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw764)

private theorem serial764 : serialCode code764 = [16, 289, 309, 560, 561] := Eq.refl [16, 289, 309, 560, 561]

private theorem decoded764 : decodeKey 4 [16, 289, 309, 560, 561] = some code764 := by
  rw [← serial764]
  exact decodeKey_serial code764 (by decide) (by decide +kernel)

private def code765 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 2, 2, 0, 3].get⟩

private def adj765 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3, 6], [4, 5, 8], [1, 5], [2, 7, 10], [2, 3], [1, 7], [4, 6], [2, 9], [8, 10], [4, 9]]

private def witness765 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (3, 1), (1, 1), (3, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 2), (5, 2), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled765 : Vector Nat 11 := #v[0, 24, 30, 16, 30, 20, 16, 20, 8, 2, 8]

private theorem bfs765 : bfsCheck 11 (adjData adj765) (witnessData witness765) = true := Eq.refl true

private theorem scores765 : scoresCheck 11 2 (witnessData witness765) scaled765.toList = true := Eq.refl true

private theorem margin765 : marginCheck 11 (adjData adj765) scaled765.toList = true := Eq.refl true

private def vertices765 : Vector code765.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code765.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code765.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code765.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code765.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code765.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code765.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code765.extra 4))⟩]

private def edges765 : List (code765.Vertex × code765.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code765.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code765.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code765.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code765.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code765.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code765.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code765.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code765.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code765.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code765.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code765.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code765.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code765.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code765.extra 4))⟩, Sum.inl 3)]

private theorem increasing765 : MostafaCompact.increasing (vertices765.toList.map (vertexKey code765)) = true := Eq.refl true

private theorem verticesChecked765 : (letI := codeOrder code765; vertexVector code765.Vertex) = vertices765 :=
  vertexVector_of_increasing code765 vertices765 increasing765

private theorem edgesChecked765 : ((orderedEdges code765) == edges765) = true := Eq.refl true

private theorem adjRaw765 : ((predecessorsFrom code765 vertices765 edges765).toList == adj765.toList) = true := Eq.refl true

private theorem adjChecked765 : (letI := codeOrder code765; indexedPredecessors code765.graph) = adj765 := by
  rw [← predecessorsFrom_eq, verticesChecked765, beq_iff_eq.mp edgesChecked765]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw765)

private theorem serial765 : serialCode code765 = [16, 290, 306, 560, 563] := Eq.refl [16, 290, 306, 560, 563]

private theorem decoded765 : decodeKey 4 [16, 290, 306, 560, 563] = some code765 := by
  rw [← serial765]
  exact decodeKey_serial code765 (by decide) (by decide +kernel)

private def code766 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 2, 2, 1, 2].get⟩

private def adj766 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3, 6], [5, 8, 9], [1, 5], [7, 8, 10], [2, 3], [1, 7], [4, 6], [2, 4], [2, 10], [4, 9]]

private def witness766 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 1), (5, 2), (5, 1), (5, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (4, 2), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (4, 2), (3, 1), (1, 1), (1, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 2), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 2), (0, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (0, 1), (3, 1), (4, 2), (2, 1), (2, 1), (3, 1)], #v[(2, 1), (1, 1), (4, 2), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (3, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (1, 1), (4, 2), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1)], #v[(5, 2), (4, 2), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled766 : Vector Nat 11 := #v[0, 27, 24, 18, 24, 20, 18, 20, 9, 6, 6]

private theorem bfs766 : bfsCheck 11 (adjData adj766) (witnessData witness766) = true := Eq.refl true

private theorem scores766 : scoresCheck 11 2 (witnessData witness766) scaled766.toList = true := Eq.refl true

private theorem margin766 : marginCheck 11 (adjData adj766) scaled766.toList = true := Eq.refl true

private def vertices766 : Vector code766.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code766.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code766.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code766.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code766.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code766.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code766.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code766.extra 4))⟩]

private def edges766 : List (code766.Vertex × code766.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code766.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code766.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code766.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code766.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code766.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code766.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code766.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code766.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code766.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code766.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code766.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code766.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code766.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code766.extra 4))⟩, Sum.inl 3)]

private theorem increasing766 : MostafaCompact.increasing (vertices766.toList.map (vertexKey code766)) = true := Eq.refl true

private theorem verticesChecked766 : (letI := codeOrder code766; vertexVector code766.Vertex) = vertices766 :=
  vertexVector_of_increasing code766 vertices766 increasing766

private theorem edgesChecked766 : ((orderedEdges code766) == edges766) = true := Eq.refl true

private theorem adjRaw766 : ((predecessorsFrom code766 vertices766 edges766).toList == adj766.toList) = true := Eq.refl true

private theorem adjChecked766 : (letI := codeOrder code766; indexedPredecessors code766.graph) = adj766 := by
  rw [← predecessorsFrom_eq, verticesChecked766, beq_iff_eq.mp edgesChecked766]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw766)

private theorem serial766 : serialCode code766 = [16, 290, 306, 561, 562] := Eq.refl [16, 290, 306, 561, 562]

private theorem decoded766 : decodeKey 4 [16, 290, 306, 561, 562] = some code766 := by
  rw [← serial766]
  exact decodeKey_serial code766 (by decide) (by decide +kernel)

private def code767 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 2, 3, 0, 2].get⟩

private def adj767 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3, 6], [4, 5, 9], [1, 5], [2, 8, 10], [2, 3], [1, 7], [6, 8], [4, 7], [2, 10], [4, 9]]

private def witness767 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 2), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 3)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 2), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 3)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 2)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 2)], #v[(5, 2), (4, 2), (1, 1), (3, 1), (0, 1), (2, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 2)], #v[(2, 1), (1, 1), (4, 2), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (5, 3), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (4, 2), (1, 1), (0, 1), (1, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 2), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 2), (2, 1), (5, 3), (4, 2), (3, 2), (0, 1), (1, 1)], #v[(6, 3), (5, 3), (2, 2), (4, 2), (1, 1), (3, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled767 : Vector Nat 11 := #v[0, 83, 87, 64, 78, 70, 46, 50, 56, 13, 11]

private theorem bfs767 : bfsCheck 11 (adjData adj767) (witnessData witness767) = true := Eq.refl true

private theorem scores767 : scoresCheck 11 6 (witnessData witness767) scaled767.toList = true := Eq.refl true

private theorem margin767 : marginCheck 11 (adjData adj767) scaled767.toList = true := Eq.refl true

private def vertices767 : Vector code767.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code767.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code767.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code767.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code767.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code767.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code767.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code767.extra 4))⟩]

private def edges767 : List (code767.Vertex × code767.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code767.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code767.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code767.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code767.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code767.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code767.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code767.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code767.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code767.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code767.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code767.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code767.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code767.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code767.extra 4))⟩, Sum.inl 3)]

private theorem increasing767 : MostafaCompact.increasing (vertices767.toList.map (vertexKey code767)) = true := Eq.refl true

private theorem verticesChecked767 : (letI := codeOrder code767; vertexVector code767.Vertex) = vertices767 :=
  vertexVector_of_increasing code767 vertices767 increasing767

private theorem edgesChecked767 : ((orderedEdges code767) == edges767) = true := Eq.refl true

private theorem adjRaw767 : ((predecessorsFrom code767 vertices767 edges767).toList == adj767.toList) = true := Eq.refl true

private theorem adjChecked767 : (letI := codeOrder code767; indexedPredecessors code767.graph) = adj767 := by
  rw [← predecessorsFrom_eq, verticesChecked767, beq_iff_eq.mp edgesChecked767]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw767)

private theorem serial767 : serialCode code767 = [16, 290, 307, 560, 562] := Eq.refl [16, 290, 307, 560, 562]

private theorem decoded767 : decodeKey 4 [16, 290, 307, 560, 562] = some code767 := by
  rw [← serial767]
  exact decodeKey_serial code767 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 756).take 12 = [[16, 289, 305, 562, 563], [16, 289, 306, 560, 564], [16, 289, 306, 561, 563], [16, 289, 306, 562, 562], [16, 289, 307, 560, 563], [16, 289, 307, 561, 562], [16, 289, 308, 560, 562], [16, 289, 308, 561, 561], [16, 289, 309, 560, 561], [16, 290, 306, 560, 563], [16, 290, 306, 561, 562], [16, 290, 307, 560, 562]] :=
  Eq.refl [[16, 289, 305, 562, 563], [16, 289, 306, 560, 564], [16, 289, 306, 561, 563], [16, 289, 306, 562, 562], [16, 289, 307, 560, 563], [16, 289, 307, 561, 562], [16, 289, 308, 560, 562], [16, 289, 308, 561, 561], [16, 289, 309, 560, 561], [16, 290, 306, 560, 563], [16, 290, 306, 561, 562], [16, 290, 307, 560, 562]]

theorem slice756 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 756 12 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded756 (MostafaFinal.strict_of_compact code756 adj756 witness756
    scaled756 2 adjChecked756.symm bfs756 scores756 margin756)
  (scoresOn_cons decoded757 (MostafaFinal.strict_of_compact code757 adj757 witness757
    scaled757 6 adjChecked757.symm bfs757 scores757 margin757)
  (scoresOn_cons decoded758 (MostafaFinal.strict_of_compact code758 adj758 witness758
    scaled758 2 adjChecked758.symm bfs758 scores758 margin758)
  (scoresOn_cons decoded759 (MostafaFinal.strict_of_compact code759 adj759 witness759
    scaled759 6 adjChecked759.symm bfs759 scores759 margin759)
  (scoresOn_cons decoded760 (MostafaFinal.strict_of_compact code760 adj760 witness760
    scaled760 2 adjChecked760.symm bfs760 scores760 margin760)
  (scoresOn_cons decoded761 (MostafaFinal.strict_of_compact code761 adj761 witness761
    scaled761 2 adjChecked761.symm bfs761 scores761 margin761)
  (scoresOn_cons decoded762 (MostafaFinal.strict_of_compact code762 adj762 witness762
    scaled762 6 adjChecked762.symm bfs762 scores762 margin762)
  (scoresOn_cons decoded763 (MostafaFinal.strict_of_compact code763 adj763 witness763
    scaled763 2 adjChecked763.symm bfs763 scores763 margin763)
  (scoresOn_cons decoded764 (MostafaFinal.strict_of_compact code764 adj764 witness764
    scaled764 2 adjChecked764.symm bfs764 scores764 margin764)
  (scoresOn_cons decoded765 (MostafaFinal.strict_of_compact code765 adj765 witness765
    scaled765 2 adjChecked765.symm bfs765 scores765 margin765)
  (scoresOn_cons decoded766 (MostafaFinal.strict_of_compact code766 adj766 witness766
    scaled766 2 adjChecked766.symm bfs766 scores766 margin766)
  (scoresOn_cons decoded767 (MostafaFinal.strict_of_compact code767 adj767 witness767
    scaled767 6 adjChecked767.symm bfs767 scores767 margin767)
  (scoresOn_nil 4)))))))))))))

end Orbit4At756N12Extra
