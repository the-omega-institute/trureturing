/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From0600/Orbit4At864N12Extra
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 864 through 875. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At864N12Extra

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code864 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 2, 1, 4].get⟩

private def adj864 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3, 5], [3, 7, 8], [1, 2], [6, 7, 11], [1, 6], [4, 5], [2, 4], [2, 9], [8, 10], [9, 11], [4, 10]]

private def witness864 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (1, 1), (1, 1), (0, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (5, 2), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (2, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled864 : Vector Nat 12 := #v[0, 29, 37, 23, 33, 16, 19, 14, 17, 10, 9, 15]

private theorem bfs864 : bfsCheck 12 (adjData adj864) (witnessData witness864) = true := Eq.refl true

private theorem scores864 : scoresCheck 12 2 (witnessData witness864) scaled864.toList = true := Eq.refl true

private theorem margin864 : marginCheck 12 (adjData adj864) scaled864.toList = true := Eq.refl true

private def vertices864 : Vector code864.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code864.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code864.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code864.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code864.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code864.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code864.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code864.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code864.extra 4))⟩]

private def edges864 : List (code864.Vertex × code864.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code864.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code864.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code864.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code864.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code864.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code864.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code864.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code864.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code864.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code864.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code864.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code864.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code864.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code864.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code864.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code864.extra 4))⟩, Sum.inl 3)]

private theorem increasing864 : MostafaCompact.increasing (vertices864.toList.map (vertexKey code864)) = true := Eq.refl true

private theorem verticesChecked864 : (letI := codeOrder code864; vertexVector code864.Vertex) = vertices864 :=
  vertexVector_of_increasing code864 vertices864 increasing864

private theorem edgesChecked864 : ((orderedEdges code864) == edges864) = true := Eq.refl true

private theorem adjRaw864 : ((predecessorsFrom code864 vertices864 edges864).toList == adj864.toList) = true := Eq.refl true

private theorem adjChecked864 : (letI := codeOrder code864; indexedPredecessors code864.graph) = adj864 := by
  rw [← predecessorsFrom_eq, verticesChecked864, beq_iff_eq.mp edgesChecked864]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw864)

private theorem serial864 : serialCode code864 = [16, 289, 306, 561, 564] := Eq.refl [16, 289, 306, 561, 564]

private theorem decoded864 : decodeKey 4 [16, 289, 306, 561, 564] = some code864 := by
  rw [← serial864]
  exact decodeKey_serial code864 (by decide) (by decide +kernel)

private def code865 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 2, 2, 3].get⟩

private def adj865 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3, 5], [3, 7, 9], [1, 2], [6, 8, 11], [1, 6], [4, 5], [2, 8], [4, 7], [2, 10], [9, 11], [4, 10]]

private def witness865 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1), (4, 2), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 2), (2, 1), (3, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1)], #v[(4, 1), (3, 1), (3, 1), (4, 2), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (4, 2), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (4, 2), (3, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (4, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled865 : Vector Nat 12 := #v[0, 31, 34, 24, 30, 18, 20, 12, 11, 14, 10, 12]

private theorem bfs865 : bfsCheck 12 (adjData adj865) (witnessData witness865) = true := Eq.refl true

private theorem scores865 : scoresCheck 12 2 (witnessData witness865) scaled865.toList = true := Eq.refl true

private theorem margin865 : marginCheck 12 (adjData adj865) scaled865.toList = true := Eq.refl true

private def vertices865 : Vector code865.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code865.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code865.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code865.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code865.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code865.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code865.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code865.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code865.extra 4))⟩]

private def edges865 : List (code865.Vertex × code865.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code865.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code865.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code865.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code865.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code865.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code865.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code865.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code865.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code865.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code865.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code865.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code865.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code865.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code865.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code865.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code865.extra 4))⟩, Sum.inl 3)]

private theorem increasing865 : MostafaCompact.increasing (vertices865.toList.map (vertexKey code865)) = true := Eq.refl true

private theorem verticesChecked865 : (letI := codeOrder code865; vertexVector code865.Vertex) = vertices865 :=
  vertexVector_of_increasing code865 vertices865 increasing865

private theorem edgesChecked865 : ((orderedEdges code865) == edges865) = true := Eq.refl true

private theorem adjRaw865 : ((predecessorsFrom code865 vertices865 edges865).toList == adj865.toList) = true := Eq.refl true

private theorem adjChecked865 : (letI := codeOrder code865; indexedPredecessors code865.graph) = adj865 := by
  rw [← predecessorsFrom_eq, verticesChecked865, beq_iff_eq.mp edgesChecked865]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw865)

private theorem serial865 : serialCode code865 = [16, 289, 306, 562, 563] := Eq.refl [16, 289, 306, 562, 563]

private theorem decoded865 : decodeKey 4 [16, 289, 306, 562, 563] = some code865 := by
  rw [← serial865]
  exact decodeKey_serial code865 (by decide) (by decide +kernel)

private def code866 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 3, 0, 4].get⟩

private def adj866 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3, 5], [3, 4, 8], [1, 2], [2, 7, 11], [1, 6], [5, 7], [4, 6], [2, 9], [8, 10], [9, 11], [4, 10]]

private def witness866 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 2), (5, 1), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled866 : Vector Nat 12 := #v[0, 30, 46, 30, 39, 10, 12, 18, 17, 7, 6, 15]

private theorem bfs866 : bfsCheck 12 (adjData adj866) (witnessData witness866) = true := Eq.refl true

private theorem scores866 : scoresCheck 12 2 (witnessData witness866) scaled866.toList = true := Eq.refl true

private theorem margin866 : marginCheck 12 (adjData adj866) scaled866.toList = true := Eq.refl true

private def vertices866 : Vector code866.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code866.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code866.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code866.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code866.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code866.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code866.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code866.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code866.extra 4))⟩]

private def edges866 : List (code866.Vertex × code866.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code866.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code866.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code866.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code866.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code866.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code866.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code866.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code866.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code866.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code866.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code866.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code866.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code866.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code866.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code866.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code866.extra 4))⟩, Sum.inl 3)]

private theorem increasing866 : MostafaCompact.increasing (vertices866.toList.map (vertexKey code866)) = true := Eq.refl true

private theorem verticesChecked866 : (letI := codeOrder code866; vertexVector code866.Vertex) = vertices866 :=
  vertexVector_of_increasing code866 vertices866 increasing866

private theorem edgesChecked866 : ((orderedEdges code866) == edges866) = true := Eq.refl true

private theorem adjRaw866 : ((predecessorsFrom code866 vertices866 edges866).toList == adj866.toList) = true := Eq.refl true

private theorem adjChecked866 : (letI := codeOrder code866; indexedPredecessors code866.graph) = adj866 := by
  rw [← predecessorsFrom_eq, verticesChecked866, beq_iff_eq.mp edgesChecked866]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw866)

private theorem serial866 : serialCode code866 = [16, 289, 307, 560, 564] := Eq.refl [16, 289, 307, 560, 564]

private theorem decoded866 : decodeKey 4 [16, 289, 307, 560, 564] = some code866 := by
  rw [← serial866]
  exact decodeKey_serial code866 (by decide) (by decide +kernel)

private def code867 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 3, 1, 3].get⟩

private def adj867 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3, 5], [3, 8, 9], [1, 2], [7, 8, 11], [1, 6], [5, 7], [4, 6], [2, 4], [2, 10], [9, 11], [4, 10]]

private def witness867 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 2), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1), (6, 3)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 2), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 3)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (1, 1), (2, 1), (3, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (4, 2), (2, 1), (2, 1), (3, 1), (4, 2)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (0, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 2), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 3), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (3, 1), (4, 2), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 2), (4, 1), (5, 3), (4, 2), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 3), (5, 3), (3, 2), (4, 2), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled867 : Vector Nat 12 := #v[0, 98, 114, 85, 93, 48, 49, 59, 48, 40, 24, 32]

private theorem bfs867 : bfsCheck 12 (adjData adj867) (witnessData witness867) = true := Eq.refl true

private theorem scores867 : scoresCheck 12 6 (witnessData witness867) scaled867.toList = true := Eq.refl true

private theorem margin867 : marginCheck 12 (adjData adj867) scaled867.toList = true := Eq.refl true

private def vertices867 : Vector code867.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code867.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code867.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code867.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code867.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code867.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code867.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code867.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code867.extra 4))⟩]

private def edges867 : List (code867.Vertex × code867.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code867.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code867.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code867.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code867.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code867.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code867.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code867.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code867.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code867.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code867.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code867.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code867.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code867.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code867.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code867.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code867.extra 4))⟩, Sum.inl 3)]

private theorem increasing867 : MostafaCompact.increasing (vertices867.toList.map (vertexKey code867)) = true := Eq.refl true

private theorem verticesChecked867 : (letI := codeOrder code867; vertexVector code867.Vertex) = vertices867 :=
  vertexVector_of_increasing code867 vertices867 increasing867

private theorem edgesChecked867 : ((orderedEdges code867) == edges867) = true := Eq.refl true

private theorem adjRaw867 : ((predecessorsFrom code867 vertices867 edges867).toList == adj867.toList) = true := Eq.refl true

private theorem adjChecked867 : (letI := codeOrder code867; indexedPredecessors code867.graph) = adj867 := by
  rw [← predecessorsFrom_eq, verticesChecked867, beq_iff_eq.mp edgesChecked867]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw867)

private theorem serial867 : serialCode code867 = [16, 289, 307, 561, 563] := Eq.refl [16, 289, 307, 561, 563]

private theorem decoded867 : decodeKey 4 [16, 289, 307, 561, 563] = some code867 := by
  rw [← serial867]
  exact decodeKey_serial code867 (by decide) (by decide +kernel)

private def code868 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 3, 2, 2].get⟩

private def adj868 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3, 5], [3, 8, 10], [1, 2], [7, 9, 11], [1, 6], [5, 7], [4, 6], [2, 9], [4, 8], [2, 11], [4, 10]]

private def witness868 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (4, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (3, 2), (3, 1), (4, 1), (4, 2), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 2), (2, 1), (3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 2), (4, 2), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (4, 1), (4, 1), (4, 1)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (3, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (4, 2), (4, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled868 : Vector Nat 12 := #v[0, 34, 34, 28, 26, 18, 18, 20, 12, 10, 12, 10]

private theorem bfs868 : bfsCheck 12 (adjData adj868) (witnessData witness868) = true := Eq.refl true

private theorem scores868 : scoresCheck 12 2 (witnessData witness868) scaled868.toList = true := Eq.refl true

private theorem margin868 : marginCheck 12 (adjData adj868) scaled868.toList = true := Eq.refl true

private def vertices868 : Vector code868.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code868.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code868.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code868.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code868.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code868.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code868.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code868.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code868.extra 4))⟩]

private def edges868 : List (code868.Vertex × code868.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code868.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code868.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code868.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code868.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code868.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code868.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code868.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code868.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code868.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code868.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code868.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code868.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code868.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code868.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code868.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code868.extra 4))⟩, Sum.inl 3)]

private theorem increasing868 : MostafaCompact.increasing (vertices868.toList.map (vertexKey code868)) = true := Eq.refl true

private theorem verticesChecked868 : (letI := codeOrder code868; vertexVector code868.Vertex) = vertices868 :=
  vertexVector_of_increasing code868 vertices868 increasing868

private theorem edgesChecked868 : ((orderedEdges code868) == edges868) = true := Eq.refl true

private theorem adjRaw868 : ((predecessorsFrom code868 vertices868 edges868).toList == adj868.toList) = true := Eq.refl true

private theorem adjChecked868 : (letI := codeOrder code868; indexedPredecessors code868.graph) = adj868 := by
  rw [← predecessorsFrom_eq, verticesChecked868, beq_iff_eq.mp edgesChecked868]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw868)

private theorem serial868 : serialCode code868 = [16, 289, 307, 562, 562] := Eq.refl [16, 289, 307, 562, 562]

private theorem decoded868 : decodeKey 4 [16, 289, 307, 562, 562] = some code868 := by
  rw [← serial868]
  exact decodeKey_serial code868 (by decide) (by decide +kernel)

private def code869 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 4, 0, 3].get⟩

private def adj869 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3, 5], [3, 4, 9], [1, 2], [2, 8, 11], [1, 6], [5, 7], [6, 8], [4, 7], [2, 10], [9, 11], [4, 10]]

private def witness869 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (4, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 2)], #v[(3, 1), (2, 1), (4, 2), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (3, 1), (4, 2), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (5, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled869 : Vector Nat 12 := #v[0, 35, 43, 32, 37, 15, 13, 16, 21, 10, 2, 8]

private theorem bfs869 : bfsCheck 12 (adjData adj869) (witnessData witness869) = true := Eq.refl true

private theorem scores869 : scoresCheck 12 2 (witnessData witness869) scaled869.toList = true := Eq.refl true

private theorem margin869 : marginCheck 12 (adjData adj869) scaled869.toList = true := Eq.refl true

private def vertices869 : Vector code869.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code869.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code869.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code869.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code869.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code869.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code869.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code869.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code869.extra 4))⟩]

private def edges869 : List (code869.Vertex × code869.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code869.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code869.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code869.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code869.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code869.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code869.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code869.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code869.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code869.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code869.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code869.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code869.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code869.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code869.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code869.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code869.extra 4))⟩, Sum.inl 3)]

private theorem increasing869 : MostafaCompact.increasing (vertices869.toList.map (vertexKey code869)) = true := Eq.refl true

private theorem verticesChecked869 : (letI := codeOrder code869; vertexVector code869.Vertex) = vertices869 :=
  vertexVector_of_increasing code869 vertices869 increasing869

private theorem edgesChecked869 : ((orderedEdges code869) == edges869) = true := Eq.refl true

private theorem adjRaw869 : ((predecessorsFrom code869 vertices869 edges869).toList == adj869.toList) = true := Eq.refl true

private theorem adjChecked869 : (letI := codeOrder code869; indexedPredecessors code869.graph) = adj869 := by
  rw [← predecessorsFrom_eq, verticesChecked869, beq_iff_eq.mp edgesChecked869]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw869)

private theorem serial869 : serialCode code869 = [16, 289, 308, 560, 563] := Eq.refl [16, 289, 308, 560, 563]

private theorem decoded869 : decodeKey 4 [16, 289, 308, 560, 563] = some code869 := by
  rw [← serial869]
  exact decodeKey_serial code869 (by decide) (by decide +kernel)

private def code870 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 4, 1, 2].get⟩

private def adj870 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3, 5], [3, 9, 10], [1, 2], [8, 9, 11], [1, 6], [5, 7], [6, 8], [4, 7], [2, 4], [2, 11], [4, 10]]

private def witness870 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (5, 1), (4, 1), (4, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (3, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (2, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 2)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (4, 1), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled870 : Vector Nat 12 := #v[0, 36, 34, 30, 26, 19, 17, 18, 20, 14, 9, 7]

private theorem bfs870 : bfsCheck 12 (adjData adj870) (witnessData witness870) = true := Eq.refl true

private theorem scores870 : scoresCheck 12 2 (witnessData witness870) scaled870.toList = true := Eq.refl true

private theorem margin870 : marginCheck 12 (adjData adj870) scaled870.toList = true := Eq.refl true

private def vertices870 : Vector code870.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code870.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code870.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code870.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code870.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code870.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code870.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code870.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code870.extra 4))⟩]

private def edges870 : List (code870.Vertex × code870.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code870.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code870.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code870.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code870.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code870.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code870.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code870.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code870.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code870.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code870.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code870.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code870.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code870.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code870.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code870.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code870.extra 4))⟩, Sum.inl 3)]

private theorem increasing870 : MostafaCompact.increasing (vertices870.toList.map (vertexKey code870)) = true := Eq.refl true

private theorem verticesChecked870 : (letI := codeOrder code870; vertexVector code870.Vertex) = vertices870 :=
  vertexVector_of_increasing code870 vertices870 increasing870

private theorem edgesChecked870 : ((orderedEdges code870) == edges870) = true := Eq.refl true

private theorem adjRaw870 : ((predecessorsFrom code870 vertices870 edges870).toList == adj870.toList) = true := Eq.refl true

private theorem adjChecked870 : (letI := codeOrder code870; indexedPredecessors code870.graph) = adj870 := by
  rw [← predecessorsFrom_eq, verticesChecked870, beq_iff_eq.mp edgesChecked870]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw870)

private theorem serial870 : serialCode code870 = [16, 289, 308, 561, 562] := Eq.refl [16, 289, 308, 561, 562]

private theorem decoded870 : decodeKey 4 [16, 289, 308, 561, 562] = some code870 := by
  rw [← serial870]
  exact decodeKey_serial code870 (by decide) (by decide +kernel)

private def code871 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 5, 0, 2].get⟩

private def adj871 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3, 5], [3, 4, 10], [1, 2], [2, 9, 11], [1, 6], [5, 7], [6, 8], [7, 9], [4, 8], [2, 11], [4, 10]]

private def witness871 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (5, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 2)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (5, 1)], #v[(4, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 2), (4, 1), (5, 1), (5, 2), (4, 2), (3, 2), (0, 1), (1, 1)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (1, 1), (5, 2), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled871 : Vector Nat 12 := #v[0, 38, 38, 32, 33, 20, 16, 16, 18, 22, 5, 4]

private theorem bfs871 : bfsCheck 12 (adjData adj871) (witnessData witness871) = true := Eq.refl true

private theorem scores871 : scoresCheck 12 2 (witnessData witness871) scaled871.toList = true := Eq.refl true

private theorem margin871 : marginCheck 12 (adjData adj871) scaled871.toList = true := Eq.refl true

private def vertices871 : Vector code871.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code871.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code871.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code871.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code871.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code871.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code871.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code871.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code871.extra 4))⟩]

private def edges871 : List (code871.Vertex × code871.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code871.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code871.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code871.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code871.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code871.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code871.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code871.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code871.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code871.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code871.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code871.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code871.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code871.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code871.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code871.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code871.extra 4))⟩, Sum.inl 3)]

private theorem increasing871 : MostafaCompact.increasing (vertices871.toList.map (vertexKey code871)) = true := Eq.refl true

private theorem verticesChecked871 : (letI := codeOrder code871; vertexVector code871.Vertex) = vertices871 :=
  vertexVector_of_increasing code871 vertices871 increasing871

private theorem edgesChecked871 : ((orderedEdges code871) == edges871) = true := Eq.refl true

private theorem adjRaw871 : ((predecessorsFrom code871 vertices871 edges871).toList == adj871.toList) = true := Eq.refl true

private theorem adjChecked871 : (letI := codeOrder code871; indexedPredecessors code871.graph) = adj871 := by
  rw [← predecessorsFrom_eq, verticesChecked871, beq_iff_eq.mp edgesChecked871]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw871)

private theorem serial871 : serialCode code871 = [16, 289, 309, 560, 562] := Eq.refl [16, 289, 309, 560, 562]

private theorem decoded871 : decodeKey 4 [16, 289, 309, 560, 562] = some code871 := by
  rw [← serial871]
  exact decodeKey_serial code871 (by decide) (by decide +kernel)

private def code872 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 5, 1, 1].get⟩

private def adj872 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3, 5], [3, 9, 11], [1, 2], [9, 10, 11], [1, 6], [5, 7], [6, 8], [7, 10], [2, 4], [4, 8], [2, 4]]

private def witness872 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 2), (2, 1), (3, 1), (4, 1), (5, 1), (4, 1), (6, 3), (4, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 2), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (5, 3), (3, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 2), (3, 1), (4, 1), (5, 3), (4, 2), (1, 1), (3, 2), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 3), (2, 1), (4, 2), (2, 1)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (0, 1), (5, 3), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (5, 3), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (3, 1), (5, 2)], #v[(4, 1), (3, 1), (5, 3), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (4, 1)], #v[(5, 1), (4, 1), (4, 2), (5, 3), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (0, 1), (2, 1), (2, 2)], #v[(6, 3), (5, 3), (3, 2), (4, 2), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 2), (2, 1), (0, 1)]]

private def scaled872 : Vector Nat 12 := #v[0, 116, 97, 92, 79, 68, 58, 56, 58, 31, 64, 31]

private theorem bfs872 : bfsCheck 12 (adjData adj872) (witnessData witness872) = true := Eq.refl true

private theorem scores872 : scoresCheck 12 6 (witnessData witness872) scaled872.toList = true := Eq.refl true

private theorem margin872 : marginCheck 12 (adjData adj872) scaled872.toList = true := Eq.refl true

private def vertices872 : Vector code872.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code872.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code872.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code872.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code872.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code872.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code872.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code872.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code872.extra 4))⟩]

private def edges872 : List (code872.Vertex × code872.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code872.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code872.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code872.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code872.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code872.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code872.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code872.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code872.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code872.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code872.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code872.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code872.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code872.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code872.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code872.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code872.extra 4))⟩, Sum.inl 3)]

private theorem increasing872 : MostafaCompact.increasing (vertices872.toList.map (vertexKey code872)) = true := Eq.refl true

private theorem verticesChecked872 : (letI := codeOrder code872; vertexVector code872.Vertex) = vertices872 :=
  vertexVector_of_increasing code872 vertices872 increasing872

private theorem edgesChecked872 : ((orderedEdges code872) == edges872) = true := Eq.refl true

private theorem adjRaw872 : ((predecessorsFrom code872 vertices872 edges872).toList == adj872.toList) = true := Eq.refl true

private theorem adjChecked872 : (letI := codeOrder code872; indexedPredecessors code872.graph) = adj872 := by
  rw [← predecessorsFrom_eq, verticesChecked872, beq_iff_eq.mp edgesChecked872]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw872)

private theorem serial872 : serialCode code872 = [16, 289, 309, 561, 561] := Eq.refl [16, 289, 309, 561, 561]

private theorem decoded872 : decodeKey 4 [16, 289, 309, 561, 561] = some code872 := by
  rw [← serial872]
  exact decodeKey_serial code872 (by decide) (by decide +kernel)

private def code873 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 6, 0, 1].get⟩

private def adj873 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3, 5], [3, 4, 10], [1, 2], [2, 10, 11], [1, 6], [5, 7], [6, 8], [7, 9], [8, 11], [2, 4], [4, 9]]

private def witness873 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (4, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (3, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (1, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (2, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 2)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (5, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (5, 2), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (3, 1)], #v[(5, 1), (4, 1), (4, 1), (5, 2), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (2, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (0, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1)]]

private def scaled873 : Vector Nat 12 := #v[0, 40, 31, 31, 27, 25, 21, 19, 19, 20, 0, 23]

private theorem bfs873 : bfsCheck 12 (adjData adj873) (witnessData witness873) = true := Eq.refl true

private theorem scores873 : scoresCheck 12 2 (witnessData witness873) scaled873.toList = true := Eq.refl true

private theorem margin873 : marginCheck 12 (adjData adj873) scaled873.toList = true := Eq.refl true

private def vertices873 : Vector code873.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code873.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code873.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code873.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code873.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code873.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code873.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code873.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code873.extra 2))⟩]

private def edges873 : List (code873.Vertex × code873.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code873.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code873.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code873.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code873.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code873.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code873.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code873.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code873.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code873.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code873.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code873.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code873.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code873.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code873.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code873.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code873.extra 4))⟩, Sum.inl 3)]

private theorem increasing873 : MostafaCompact.increasing (vertices873.toList.map (vertexKey code873)) = true := Eq.refl true

private theorem verticesChecked873 : (letI := codeOrder code873; vertexVector code873.Vertex) = vertices873 :=
  vertexVector_of_increasing code873 vertices873 increasing873

private theorem edgesChecked873 : ((orderedEdges code873) == edges873) = true := Eq.refl true

private theorem adjRaw873 : ((predecessorsFrom code873 vertices873 edges873).toList == adj873.toList) = true := Eq.refl true

private theorem adjChecked873 : (letI := codeOrder code873; indexedPredecessors code873.graph) = adj873 := by
  rw [← predecessorsFrom_eq, verticesChecked873, beq_iff_eq.mp edgesChecked873]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw873)

private theorem serial873 : serialCode code873 = [16, 289, 310, 560, 561] := Eq.refl [16, 289, 310, 560, 561]

private theorem decoded873 : decodeKey 4 [16, 289, 310, 560, 561] = some code873 := by
  rw [← serial873]
  exact decodeKey_serial code873 (by decide) (by decide +kernel)

private def code874 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 2, 2, 0, 4].get⟩

private def adj874 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3, 6], [4, 5, 8], [1, 5], [2, 7, 11], [2, 3], [1, 7], [4, 6], [2, 9], [8, 10], [9, 11], [4, 10]]

private def witness874 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (3, 1), (1, 1), (3, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 2), (3, 1), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 2), (5, 2), (2, 1), (4, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled874 : Vector Nat 12 := #v[0, 26, 40, 18, 40, 24, 18, 24, 16, 6, 6, 16]

private theorem bfs874 : bfsCheck 12 (adjData adj874) (witnessData witness874) = true := Eq.refl true

private theorem scores874 : scoresCheck 12 2 (witnessData witness874) scaled874.toList = true := Eq.refl true

private theorem margin874 : marginCheck 12 (adjData adj874) scaled874.toList = true := Eq.refl true

private def vertices874 : Vector code874.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code874.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code874.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code874.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code874.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code874.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code874.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code874.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code874.extra 4))⟩]

private def edges874 : List (code874.Vertex × code874.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code874.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code874.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code874.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code874.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code874.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code874.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code874.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code874.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code874.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code874.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code874.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code874.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code874.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code874.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code874.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code874.extra 4))⟩, Sum.inl 3)]

private theorem increasing874 : MostafaCompact.increasing (vertices874.toList.map (vertexKey code874)) = true := Eq.refl true

private theorem verticesChecked874 : (letI := codeOrder code874; vertexVector code874.Vertex) = vertices874 :=
  vertexVector_of_increasing code874 vertices874 increasing874

private theorem edgesChecked874 : ((orderedEdges code874) == edges874) = true := Eq.refl true

private theorem adjRaw874 : ((predecessorsFrom code874 vertices874 edges874).toList == adj874.toList) = true := Eq.refl true

private theorem adjChecked874 : (letI := codeOrder code874; indexedPredecessors code874.graph) = adj874 := by
  rw [← predecessorsFrom_eq, verticesChecked874, beq_iff_eq.mp edgesChecked874]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw874)

private theorem serial874 : serialCode code874 = [16, 290, 306, 560, 564] := Eq.refl [16, 290, 306, 560, 564]

private theorem decoded874 : decodeKey 4 [16, 290, 306, 560, 564] = some code874 := by
  rw [← serial874]
  exact decodeKey_serial code874 (by decide) (by decide +kernel)

private def code875 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 2, 2, 1, 3].get⟩

private def adj875 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3, 6], [5, 8, 9], [1, 5], [7, 8, 11], [2, 3], [1, 7], [4, 6], [2, 4], [2, 10], [9, 11], [4, 10]]

private def witness875 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 1), (5, 2), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (4, 2), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (4, 2), (3, 1), (1, 1), (1, 1), (2, 1), (3, 2)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 2), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 3)], #v[(4, 1), (3, 1), (2, 1), (4, 2), (0, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (0, 1), (3, 1), (4, 2), (2, 1), (2, 1), (3, 1), (4, 2)], #v[(2, 1), (1, 1), (4, 2), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (3, 1), (5, 3), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (1, 1), (4, 2), (1, 1), (0, 1), (2, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 2), (4, 2), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (3, 2), (2, 1), (5, 3), (4, 2), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 2), (5, 2), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 2), (5, 3), (1, 1), (4, 2), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled875 : Vector Nat 12 := #v[0, 91, 101, 62, 101, 72, 62, 72, 43, 35, 22, 35]

private theorem bfs875 : bfsCheck 12 (adjData adj875) (witnessData witness875) = true := Eq.refl true

private theorem scores875 : scoresCheck 12 6 (witnessData witness875) scaled875.toList = true := Eq.refl true

private theorem margin875 : marginCheck 12 (adjData adj875) scaled875.toList = true := Eq.refl true

private def vertices875 : Vector code875.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code875.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code875.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code875.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code875.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code875.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code875.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code875.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code875.extra 4))⟩]

private def edges875 : List (code875.Vertex × code875.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code875.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code875.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code875.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code875.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code875.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code875.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code875.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code875.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code875.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code875.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code875.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code875.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code875.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code875.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code875.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code875.extra 4))⟩, Sum.inl 3)]

private theorem increasing875 : MostafaCompact.increasing (vertices875.toList.map (vertexKey code875)) = true := Eq.refl true

private theorem verticesChecked875 : (letI := codeOrder code875; vertexVector code875.Vertex) = vertices875 :=
  vertexVector_of_increasing code875 vertices875 increasing875

private theorem edgesChecked875 : ((orderedEdges code875) == edges875) = true := Eq.refl true

private theorem adjRaw875 : ((predecessorsFrom code875 vertices875 edges875).toList == adj875.toList) = true := Eq.refl true

private theorem adjChecked875 : (letI := codeOrder code875; indexedPredecessors code875.graph) = adj875 := by
  rw [← predecessorsFrom_eq, verticesChecked875, beq_iff_eq.mp edgesChecked875]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw875)

private theorem serial875 : serialCode code875 = [16, 290, 306, 561, 563] := Eq.refl [16, 290, 306, 561, 563]

private theorem decoded875 : decodeKey 4 [16, 290, 306, 561, 563] = some code875 := by
  rw [← serial875]
  exact decodeKey_serial code875 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 864).take 12 = [[16, 289, 306, 561, 564], [16, 289, 306, 562, 563], [16, 289, 307, 560, 564], [16, 289, 307, 561, 563], [16, 289, 307, 562, 562], [16, 289, 308, 560, 563], [16, 289, 308, 561, 562], [16, 289, 309, 560, 562], [16, 289, 309, 561, 561], [16, 289, 310, 560, 561], [16, 290, 306, 560, 564], [16, 290, 306, 561, 563]] :=
  Eq.refl [[16, 289, 306, 561, 564], [16, 289, 306, 562, 563], [16, 289, 307, 560, 564], [16, 289, 307, 561, 563], [16, 289, 307, 562, 562], [16, 289, 308, 560, 563], [16, 289, 308, 561, 562], [16, 289, 309, 560, 562], [16, 289, 309, 561, 561], [16, 289, 310, 560, 561], [16, 290, 306, 560, 564], [16, 290, 306, 561, 563]]

theorem slice864 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 864 12 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded864 (MostafaFinal.strict_of_compact code864 adj864 witness864
    scaled864 2 adjChecked864.symm bfs864 scores864 margin864)
  (scoresOn_cons decoded865 (MostafaFinal.strict_of_compact code865 adj865 witness865
    scaled865 2 adjChecked865.symm bfs865 scores865 margin865)
  (scoresOn_cons decoded866 (MostafaFinal.strict_of_compact code866 adj866 witness866
    scaled866 2 adjChecked866.symm bfs866 scores866 margin866)
  (scoresOn_cons decoded867 (MostafaFinal.strict_of_compact code867 adj867 witness867
    scaled867 6 adjChecked867.symm bfs867 scores867 margin867)
  (scoresOn_cons decoded868 (MostafaFinal.strict_of_compact code868 adj868 witness868
    scaled868 2 adjChecked868.symm bfs868 scores868 margin868)
  (scoresOn_cons decoded869 (MostafaFinal.strict_of_compact code869 adj869 witness869
    scaled869 2 adjChecked869.symm bfs869 scores869 margin869)
  (scoresOn_cons decoded870 (MostafaFinal.strict_of_compact code870 adj870 witness870
    scaled870 2 adjChecked870.symm bfs870 scores870 margin870)
  (scoresOn_cons decoded871 (MostafaFinal.strict_of_compact code871 adj871 witness871
    scaled871 2 adjChecked871.symm bfs871 scores871 margin871)
  (scoresOn_cons decoded872 (MostafaFinal.strict_of_compact code872 adj872 witness872
    scaled872 6 adjChecked872.symm bfs872 scores872 margin872)
  (scoresOn_cons decoded873 (MostafaFinal.strict_of_compact code873 adj873 witness873
    scaled873 2 adjChecked873.symm bfs873 scores873 margin873)
  (scoresOn_cons decoded874 (MostafaFinal.strict_of_compact code874 adj874 witness874
    scaled874 2 adjChecked874.symm bfs874 scores874 margin874)
  (scoresOn_cons decoded875 (MostafaFinal.strict_of_compact code875 adj875 witness875
    scaled875 6 adjChecked875.symm bfs875 scores875 margin875)
  (scoresOn_nil 4)))))))))))))

end Orbit4At864N12Extra
