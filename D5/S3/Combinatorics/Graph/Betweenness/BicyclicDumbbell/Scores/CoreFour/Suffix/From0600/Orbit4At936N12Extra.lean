/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From0600/Orbit4At936N12Extra
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 936 through 947. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At936N12Extra

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code936 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 1, 1, 0, 4].get⟩

private def adj936 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 6, 8], [2, 4], [4, 7, 11], [2, 6], [4, 9], [8, 10], [9, 11], [6, 10]]

private def witness936 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (5, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (4, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (3, 2), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 2), (4, 2), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled936 : Vector Nat 12 := #v[0, 20, 50, 36, 33, 24, 33, 24, 16, 5, 5, 16]

private theorem bfs936 : bfsCheck 12 (adjData adj936) (witnessData witness936) = true := Eq.refl true

private theorem scores936 : scoresCheck 12 2 (witnessData witness936) scaled936.toList = true := Eq.refl true

private theorem margin936 : marginCheck 12 (adjData adj936) scaled936.toList = true := Eq.refl true

private def vertices936 : Vector code936.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code936.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code936.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code936.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code936.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code936.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code936.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code936.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code936.extra 4))⟩]

private def edges936 : List (code936.Vertex × code936.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code936.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code936.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code936.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code936.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code936.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code936.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code936.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code936.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code936.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code936.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code936.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code936.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code936.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code936.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code936.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code936.extra 4))⟩, Sum.inl 3)]

private theorem increasing936 : MostafaCompact.increasing (vertices936.toList.map (vertexKey code936)) = true := Eq.refl true

private theorem verticesChecked936 : (letI := codeOrder code936; vertexVector code936.Vertex) = vertices936 :=
  vertexVector_of_increasing code936 vertices936 increasing936

private theorem edgesChecked936 : ((orderedEdges code936) == edges936) = true := Eq.refl true

private theorem adjRaw936 : ((predecessorsFrom code936 vertices936 edges936).toList == adj936.toList) = true := Eq.refl true

private theorem adjChecked936 : (letI := codeOrder code936; indexedPredecessors code936.graph) = adj936 := by
  rw [← predecessorsFrom_eq, verticesChecked936, beq_iff_eq.mp edgesChecked936]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw936)

private theorem serial936 : serialCode code936 = [18, 289, 305, 560, 564] := Eq.refl [18, 289, 305, 560, 564]

private theorem decoded936 : decodeKey 4 [18, 289, 305, 560, 564] = some code936 := by
  rw [← serial936]
  exact decodeKey_serial code936 (by decide) (by decide +kernel)

private def code937 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 1, 1, 1, 3].get⟩

private def adj937 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 8, 9], [2, 4], [7, 8, 11], [2, 6], [4, 6], [4, 10], [9, 11], [6, 10]]

private def witness937 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (5, 1), (4, 1), (6, 2), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (4, 1), (3, 1), (5, 2), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 2), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 2), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (1, 1), (1, 1), (2, 1), (3, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (2, 1), (2, 1), (3, 1), (4, 3)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 2), (0, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1), (4, 3), (3, 1), (2, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (1, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (3, 2), (4, 3), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 1), (3, 1), (2, 1), (3, 1), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 2), (4, 3), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled937 : Vector Nat 12 := #v[0, 60, 160, 108, 89, 77, 89, 77, 22, 32, 16, 32]

private theorem bfs937 : bfsCheck 12 (adjData adj937) (witnessData witness937) = true := Eq.refl true

private theorem scores937 : scoresCheck 12 6 (witnessData witness937) scaled937.toList = true := Eq.refl true

private theorem margin937 : marginCheck 12 (adjData adj937) scaled937.toList = true := Eq.refl true

private def vertices937 : Vector code937.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code937.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code937.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code937.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code937.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code937.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code937.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code937.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code937.extra 4))⟩]

private def edges937 : List (code937.Vertex × code937.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code937.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code937.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code937.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code937.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code937.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code937.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code937.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code937.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code937.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code937.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code937.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code937.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code937.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code937.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code937.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code937.extra 4))⟩, Sum.inl 3)]

private theorem increasing937 : MostafaCompact.increasing (vertices937.toList.map (vertexKey code937)) = true := Eq.refl true

private theorem verticesChecked937 : (letI := codeOrder code937; vertexVector code937.Vertex) = vertices937 :=
  vertexVector_of_increasing code937 vertices937 increasing937

private theorem edgesChecked937 : ((orderedEdges code937) == edges937) = true := Eq.refl true

private theorem adjRaw937 : ((predecessorsFrom code937 vertices937 edges937).toList == adj937.toList) = true := Eq.refl true

private theorem adjChecked937 : (letI := codeOrder code937; indexedPredecessors code937.graph) = adj937 := by
  rw [← predecessorsFrom_eq, verticesChecked937, beq_iff_eq.mp edgesChecked937]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw937)

private theorem serial937 : serialCode code937 = [18, 289, 305, 561, 563] := Eq.refl [18, 289, 305, 561, 563]

private theorem decoded937 : decodeKey 4 [18, 289, 305, 561, 563] = some code937 := by
  rw [← serial937]
  exact decodeKey_serial code937 (by decide) (by decide +kernel)

private def code938 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 1, 1, 2, 2].get⟩

private def adj938 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 8, 10], [2, 4], [7, 9, 11], [2, 6], [4, 9], [6, 8], [4, 11], [6, 10]]

private def witness938 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (5, 1), (4, 1), (6, 1), (6, 1), (6, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (4, 1), (3, 1), (5, 1), (5, 1), (5, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (3, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (4, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (3, 2), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (3, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 2), (3, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled938 : Vector Nat 12 := #v[0, 20, 54, 36, 28, 26, 28, 26, 6, 6, 6, 6]

private theorem bfs938 : bfsCheck 12 (adjData adj938) (witnessData witness938) = true := Eq.refl true

private theorem scores938 : scoresCheck 12 2 (witnessData witness938) scaled938.toList = true := Eq.refl true

private theorem margin938 : marginCheck 12 (adjData adj938) scaled938.toList = true := Eq.refl true

private def vertices938 : Vector code938.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code938.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code938.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code938.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code938.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code938.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code938.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code938.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code938.extra 4))⟩]

private def edges938 : List (code938.Vertex × code938.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code938.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code938.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code938.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code938.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code938.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code938.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code938.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code938.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code938.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code938.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code938.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code938.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code938.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code938.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code938.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code938.extra 4))⟩, Sum.inl 3)]

private theorem increasing938 : MostafaCompact.increasing (vertices938.toList.map (vertexKey code938)) = true := Eq.refl true

private theorem verticesChecked938 : (letI := codeOrder code938; vertexVector code938.Vertex) = vertices938 :=
  vertexVector_of_increasing code938 vertices938 increasing938

private theorem edgesChecked938 : ((orderedEdges code938) == edges938) = true := Eq.refl true

private theorem adjRaw938 : ((predecessorsFrom code938 vertices938 edges938).toList == adj938.toList) = true := Eq.refl true

private theorem adjChecked938 : (letI := codeOrder code938; indexedPredecessors code938.graph) = adj938 := by
  rw [← predecessorsFrom_eq, verticesChecked938, beq_iff_eq.mp edgesChecked938]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw938)

private theorem serial938 : serialCode code938 = [18, 289, 305, 562, 562] := Eq.refl [18, 289, 305, 562, 562]

private theorem decoded938 : decodeKey 4 [18, 289, 305, 562, 562] = some code938 := by
  rw [← serial938]
  exact decodeKey_serial code938 (by decide) (by decide +kernel)

private def code939 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 1, 2, 0, 3].get⟩

private def adj939 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 6, 9], [2, 4], [4, 8, 11], [2, 8], [6, 7], [4, 10], [9, 11], [6, 10]]

private def witness939 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (6, 2), (4, 1), (5, 1), (6, 1), (7, 1), (7, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (5, 2), (3, 1), (4, 1), (5, 1), (6, 1), (6, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (3, 2), (1, 1), (2, 1), (3, 1), (4, 1), (4, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 2), (2, 1), (3, 1), (4, 1), (5, 1), (5, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (2, 1), (3, 1), (3, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (0, 1), (1, 1), (4, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 2), (1, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (2, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (2, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled939 : Vector Nat 12 := #v[0, 20, 53, 36, 39, 34, 27, 17, 16, 12, 2, 6]

private theorem bfs939 : bfsCheck 12 (adjData adj939) (witnessData witness939) = true := Eq.refl true

private theorem scores939 : scoresCheck 12 2 (witnessData witness939) scaled939.toList = true := Eq.refl true

private theorem margin939 : marginCheck 12 (adjData adj939) scaled939.toList = true := Eq.refl true

private def vertices939 : Vector code939.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code939.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code939.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code939.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code939.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code939.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code939.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code939.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code939.extra 4))⟩]

private def edges939 : List (code939.Vertex × code939.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code939.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code939.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code939.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code939.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code939.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code939.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code939.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code939.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code939.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code939.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code939.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code939.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code939.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code939.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code939.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code939.extra 4))⟩, Sum.inl 3)]

private theorem increasing939 : MostafaCompact.increasing (vertices939.toList.map (vertexKey code939)) = true := Eq.refl true

private theorem verticesChecked939 : (letI := codeOrder code939; vertexVector code939.Vertex) = vertices939 :=
  vertexVector_of_increasing code939 vertices939 increasing939

private theorem edgesChecked939 : ((orderedEdges code939) == edges939) = true := Eq.refl true

private theorem adjRaw939 : ((predecessorsFrom code939 vertices939 edges939).toList == adj939.toList) = true := Eq.refl true

private theorem adjChecked939 : (letI := codeOrder code939; indexedPredecessors code939.graph) = adj939 := by
  rw [← predecessorsFrom_eq, verticesChecked939, beq_iff_eq.mp edgesChecked939]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw939)

private theorem serial939 : serialCode code939 = [18, 289, 306, 560, 563] := Eq.refl [18, 289, 306, 560, 563]

private theorem decoded939 : decodeKey 4 [18, 289, 306, 560, 563] = some code939 := by
  rw [← serial939]
  exact decodeKey_serial code939 (by decide) (by decide +kernel)

private def code940 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 1, 2, 1, 2].get⟩

private def adj940 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 9, 10], [2, 4], [8, 9, 11], [2, 8], [6, 7], [4, 6], [4, 11], [6, 10]]

private def witness940 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (6, 1), (4, 1), (5, 1), (6, 1), (6, 1), (7, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (5, 1), (6, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (1, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (2, 1), (4, 2), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled940 : Vector Nat 12 := #v[0, 20, 55, 36, 31, 31, 19, 22, 19, 6, 8, 5]

private theorem bfs940 : bfsCheck 12 (adjData adj940) (witnessData witness940) = true := Eq.refl true

private theorem scores940 : scoresCheck 12 2 (witnessData witness940) scaled940.toList = true := Eq.refl true

private theorem margin940 : marginCheck 12 (adjData adj940) scaled940.toList = true := Eq.refl true

private def vertices940 : Vector code940.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code940.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code940.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code940.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code940.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code940.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code940.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code940.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code940.extra 4))⟩]

private def edges940 : List (code940.Vertex × code940.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code940.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code940.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code940.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code940.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code940.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code940.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code940.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code940.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code940.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code940.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code940.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code940.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code940.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code940.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code940.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code940.extra 4))⟩, Sum.inl 3)]

private theorem increasing940 : MostafaCompact.increasing (vertices940.toList.map (vertexKey code940)) = true := Eq.refl true

private theorem verticesChecked940 : (letI := codeOrder code940; vertexVector code940.Vertex) = vertices940 :=
  vertexVector_of_increasing code940 vertices940 increasing940

private theorem edgesChecked940 : ((orderedEdges code940) == edges940) = true := Eq.refl true

private theorem adjRaw940 : ((predecessorsFrom code940 vertices940 edges940).toList == adj940.toList) = true := Eq.refl true

private theorem adjChecked940 : (letI := codeOrder code940; indexedPredecessors code940.graph) = adj940 := by
  rw [← predecessorsFrom_eq, verticesChecked940, beq_iff_eq.mp edgesChecked940]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw940)

private theorem serial940 : serialCode code940 = [18, 289, 306, 561, 562] := Eq.refl [18, 289, 306, 561, 562]

private theorem decoded940 : decodeKey 4 [18, 289, 306, 561, 562] = some code940 := by
  rw [← serial940]
  exact decodeKey_serial code940 (by decide) (by decide +kernel)

private def code941 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 1, 3, 0, 2].get⟩

private def adj941 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 6, 10], [2, 4], [4, 9, 11], [2, 8], [7, 9], [6, 8], [4, 11], [6, 10]]

private def witness941 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (6, 1), (4, 1), (5, 1), (6, 1), (6, 1), (7, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (5, 1), (6, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 2)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (2, 2), (4, 1), (4, 2), (3, 2), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 2), (3, 2), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled941 : Vector Nat 12 := #v[0, 20, 56, 36, 37, 36, 22, 18, 14, 12, 6, 3]

private theorem bfs941 : bfsCheck 12 (adjData adj941) (witnessData witness941) = true := Eq.refl true

private theorem scores941 : scoresCheck 12 2 (witnessData witness941) scaled941.toList = true := Eq.refl true

private theorem margin941 : marginCheck 12 (adjData adj941) scaled941.toList = true := Eq.refl true

private def vertices941 : Vector code941.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code941.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code941.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code941.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code941.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code941.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code941.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code941.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code941.extra 4))⟩]

private def edges941 : List (code941.Vertex × code941.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code941.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code941.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code941.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code941.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code941.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code941.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code941.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code941.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code941.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code941.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code941.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code941.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code941.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code941.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code941.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code941.extra 4))⟩, Sum.inl 3)]

private theorem increasing941 : MostafaCompact.increasing (vertices941.toList.map (vertexKey code941)) = true := Eq.refl true

private theorem verticesChecked941 : (letI := codeOrder code941; vertexVector code941.Vertex) = vertices941 :=
  vertexVector_of_increasing code941 vertices941 increasing941

private theorem edgesChecked941 : ((orderedEdges code941) == edges941) = true := Eq.refl true

private theorem adjRaw941 : ((predecessorsFrom code941 vertices941 edges941).toList == adj941.toList) = true := Eq.refl true

private theorem adjChecked941 : (letI := codeOrder code941; indexedPredecessors code941.graph) = adj941 := by
  rw [← predecessorsFrom_eq, verticesChecked941, beq_iff_eq.mp edgesChecked941]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw941)

private theorem serial941 : serialCode code941 = [18, 289, 307, 560, 562] := Eq.refl [18, 289, 307, 560, 562]

private theorem decoded941 : decodeKey 4 [18, 289, 307, 560, 562] = some code941 := by
  rw [← serial941]
  exact decodeKey_serial code941 (by decide) (by decide +kernel)

private def code942 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 1, 3, 1, 1].get⟩

private def adj942 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 10, 11], [2, 4], [9, 10, 11], [2, 8], [7, 9], [6, 8], [4, 6], [4, 6]]

private def witness942 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (7, 3), (4, 1), (5, 1), (6, 1), (6, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (6, 3), (3, 1), (4, 1), (5, 1), (5, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (4, 3), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (5, 3), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 2), (3, 1), (4, 3), (3, 2), (1, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (3, 1), (4, 3), (2, 1), (2, 1)], #v[(7, 3), (6, 3), (4, 3), (5, 3), (2, 2), (3, 2), (0, 1), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 2), (4, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (4, 3), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 2), (4, 3), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (0, 1), (2, 2)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (2, 2), (0, 1)]]

private def scaled942 : Vector Nat 12 := #v[0, 60, 172, 108, 95, 102, 47, 66, 52, 42, 21, 21]

private theorem bfs942 : bfsCheck 12 (adjData adj942) (witnessData witness942) = true := Eq.refl true

private theorem scores942 : scoresCheck 12 6 (witnessData witness942) scaled942.toList = true := Eq.refl true

private theorem margin942 : marginCheck 12 (adjData adj942) scaled942.toList = true := Eq.refl true

private def vertices942 : Vector code942.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code942.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code942.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code942.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code942.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code942.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code942.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code942.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code942.extra 4))⟩]

private def edges942 : List (code942.Vertex × code942.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code942.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code942.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code942.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code942.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code942.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code942.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code942.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code942.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code942.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code942.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code942.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code942.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code942.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code942.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code942.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code942.extra 4))⟩, Sum.inl 3)]

private theorem increasing942 : MostafaCompact.increasing (vertices942.toList.map (vertexKey code942)) = true := Eq.refl true

private theorem verticesChecked942 : (letI := codeOrder code942; vertexVector code942.Vertex) = vertices942 :=
  vertexVector_of_increasing code942 vertices942 increasing942

private theorem edgesChecked942 : ((orderedEdges code942) == edges942) = true := Eq.refl true

private theorem adjRaw942 : ((predecessorsFrom code942 vertices942 edges942).toList == adj942.toList) = true := Eq.refl true

private theorem adjChecked942 : (letI := codeOrder code942; indexedPredecessors code942.graph) = adj942 := by
  rw [← predecessorsFrom_eq, verticesChecked942, beq_iff_eq.mp edgesChecked942]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw942)

private theorem serial942 : serialCode code942 = [18, 289, 307, 561, 561] := Eq.refl [18, 289, 307, 561, 561]

private theorem decoded942 : decodeKey 4 [18, 289, 307, 561, 561] = some code942 := by
  rw [← serial942]
  exact decodeKey_serial code942 (by decide) (by decide +kernel)

private def code943 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 1, 4, 0, 1].get⟩

private def adj943 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 6, 11], [2, 4], [4, 10, 11], [2, 8], [7, 9], [8, 10], [6, 9], [4, 6]]

private def witness943 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (6, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (0, 1), (4, 2), (3, 1), (2, 1), (1, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (4, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 1), (4, 2), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (0, 1)]]

private def scaled943 : Vector Nat 12 := #v[0, 20, 59, 36, 30, 34, 18, 24, 18, 14, 13, 0]

private theorem bfs943 : bfsCheck 12 (adjData adj943) (witnessData witness943) = true := Eq.refl true

private theorem scores943 : scoresCheck 12 2 (witnessData witness943) scaled943.toList = true := Eq.refl true

private theorem margin943 : marginCheck 12 (adjData adj943) scaled943.toList = true := Eq.refl true

private def vertices943 : Vector code943.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code943.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code943.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code943.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code943.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code943.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code943.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code943.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code943.extra 4))⟩]

private def edges943 : List (code943.Vertex × code943.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code943.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code943.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code943.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code943.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code943.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code943.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code943.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code943.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code943.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code943.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code943.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code943.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code943.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code943.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code943.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code943.extra 4))⟩, Sum.inl 3)]

private theorem increasing943 : MostafaCompact.increasing (vertices943.toList.map (vertexKey code943)) = true := Eq.refl true

private theorem verticesChecked943 : (letI := codeOrder code943; vertexVector code943.Vertex) = vertices943 :=
  vertexVector_of_increasing code943 vertices943 increasing943

private theorem edgesChecked943 : ((orderedEdges code943) == edges943) = true := Eq.refl true

private theorem adjRaw943 : ((predecessorsFrom code943 vertices943 edges943).toList == adj943.toList) = true := Eq.refl true

private theorem adjChecked943 : (letI := codeOrder code943; indexedPredecessors code943.graph) = adj943 := by
  rw [← predecessorsFrom_eq, verticesChecked943, beq_iff_eq.mp edgesChecked943]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw943)

private theorem serial943 : serialCode code943 = [18, 289, 308, 560, 561] := Eq.refl [18, 289, 308, 560, 561]

private theorem decoded943 : decodeKey 4 [18, 289, 308, 560, 561] = some code943 := by
  rw [← serial943]
  exact decodeKey_serial code943 (by decide) (by decide +kernel)

private def code944 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 2, 2, 0, 2].get⟩

private def adj944 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 5, 8], [1, 2], [6, 7, 10], [2, 7], [4, 9, 11], [4, 5], [2, 9], [6, 8], [4, 11], [6, 10]]

private def witness944 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (6, 1), (4, 1), (6, 1), (5, 1), (4, 1), (5, 1), (7, 1), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (5, 1), (3, 1), (5, 1), (4, 1), (3, 1), (4, 1), (6, 1), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (4, 1), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 1), (5, 1), (5, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 2)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (2, 1), (3, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1), (1, 1), (3, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (3, 1), (2, 2), (2, 1), (4, 2), (3, 2), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 2), (4, 2), (1, 1), (3, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled944 : Vector Nat 12 := #v[0, 20, 54, 36, 25, 26, 25, 24, 26, 24, 3, 3]

private theorem bfs944 : bfsCheck 12 (adjData adj944) (witnessData witness944) = true := Eq.refl true

private theorem scores944 : scoresCheck 12 2 (witnessData witness944) scaled944.toList = true := Eq.refl true

private theorem margin944 : marginCheck 12 (adjData adj944) scaled944.toList = true := Eq.refl true

private def vertices944 : Vector code944.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code944.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code944.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code944.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code944.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code944.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code944.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code944.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code944.extra 4))⟩]

private def edges944 : List (code944.Vertex × code944.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code944.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code944.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code944.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code944.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code944.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code944.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code944.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code944.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code944.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code944.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code944.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code944.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code944.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code944.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code944.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code944.extra 4))⟩, Sum.inl 3)]

private theorem increasing944 : MostafaCompact.increasing (vertices944.toList.map (vertexKey code944)) = true := Eq.refl true

private theorem verticesChecked944 : (letI := codeOrder code944; vertexVector code944.Vertex) = vertices944 :=
  vertexVector_of_increasing code944 vertices944 increasing944

private theorem edgesChecked944 : ((orderedEdges code944) == edges944) = true := Eq.refl true

private theorem adjRaw944 : ((predecessorsFrom code944 vertices944 edges944).toList == adj944.toList) = true := Eq.refl true

private theorem adjChecked944 : (letI := codeOrder code944; indexedPredecessors code944.graph) = adj944 := by
  rw [← predecessorsFrom_eq, verticesChecked944, beq_iff_eq.mp edgesChecked944]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw944)

private theorem serial944 : serialCode code944 = [18, 290, 306, 560, 562] := Eq.refl [18, 290, 306, 560, 562]

private theorem decoded944 : decodeKey 4 [18, 290, 306, 560, 562] = some code944 := by
  rw [← serial944]
  exact decodeKey_serial code944 (by decide) (by decide +kernel)

private def code945 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 2, 2, 1, 1].get⟩

private def adj945 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 5, 8], [1, 2], [7, 10, 11], [2, 7], [9, 10, 11], [4, 5], [2, 9], [6, 8], [4, 6], [4, 6]]

private def witness945 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (6, 1), (4, 1), (6, 1), (5, 1), (4, 1), (5, 1), (7, 2), (7, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (5, 1), (3, 1), (5, 1), (4, 1), (3, 1), (4, 1), (6, 2), (6, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (4, 2), (4, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 1), (5, 2), (5, 2)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (0, 1), (2, 1), (2, 2), (1, 1), (4, 3), (3, 2), (1, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (4, 3), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 2), (4, 3), (0, 1), (3, 2), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (3, 2), (0, 1), (3, 1), (4, 3), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (4, 3), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 2), (3, 1), (1, 1), (4, 3), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (0, 1), (2, 2)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (2, 2), (0, 1)]]

private def scaled945 : Vector Nat 12 := #v[0, 60, 168, 108, 65, 82, 65, 72, 82, 72, 15, 15]

private theorem bfs945 : bfsCheck 12 (adjData adj945) (witnessData witness945) = true := Eq.refl true

private theorem scores945 : scoresCheck 12 6 (witnessData witness945) scaled945.toList = true := Eq.refl true

private theorem margin945 : marginCheck 12 (adjData adj945) scaled945.toList = true := Eq.refl true

private def vertices945 : Vector code945.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code945.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code945.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code945.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code945.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code945.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code945.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code945.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code945.extra 4))⟩]

private def edges945 : List (code945.Vertex × code945.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code945.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code945.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code945.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code945.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code945.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code945.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code945.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code945.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code945.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code945.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code945.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code945.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code945.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code945.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code945.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code945.extra 4))⟩, Sum.inl 3)]

private theorem increasing945 : MostafaCompact.increasing (vertices945.toList.map (vertexKey code945)) = true := Eq.refl true

private theorem verticesChecked945 : (letI := codeOrder code945; vertexVector code945.Vertex) = vertices945 :=
  vertexVector_of_increasing code945 vertices945 increasing945

private theorem edgesChecked945 : ((orderedEdges code945) == edges945) = true := Eq.refl true

private theorem adjRaw945 : ((predecessorsFrom code945 vertices945 edges945).toList == adj945.toList) = true := Eq.refl true

private theorem adjChecked945 : (letI := codeOrder code945; indexedPredecessors code945.graph) = adj945 := by
  rw [← predecessorsFrom_eq, verticesChecked945, beq_iff_eq.mp edgesChecked945]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw945)

private theorem serial945 : serialCode code945 = [18, 290, 306, 561, 561] := Eq.refl [18, 290, 306, 561, 561]

private theorem decoded945 : decodeKey 4 [18, 290, 306, 561, 561] = some code945 := by
  rw [← serial945]
  exact decodeKey_serial code945 (by decide) (by decide +kernel)

private def code946 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 2, 3, 0, 1].get⟩

private def adj946 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 5, 8], [1, 2], [6, 7, 11], [2, 7], [4, 10, 11], [4, 5], [2, 9], [8, 10], [6, 9], [4, 6]]

private def witness946 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (6, 1), (4, 1), (7, 2), (5, 1), (4, 1), (5, 1), (6, 1), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (5, 1), (3, 1), (6, 2), (4, 1), (3, 1), (4, 1), (5, 1), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (1, 1), (4, 2), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 1), (5, 2), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (0, 1), (2, 1), (1, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (1, 1), (3, 1), (0, 1), (2, 1), (3, 1), (2, 1), (1, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (4, 2), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (2, 1), (4, 2), (1, 1), (0, 1), (1, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (4, 2), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (3, 1), (1, 1), (2, 1), (4, 1), (3, 1), (2, 1), (0, 1)]]

private def scaled946 : Vector Nat 12 := #v[0, 20, 57, 36, 24, 32, 15, 28, 24, 20, 16, 0]

private theorem bfs946 : bfsCheck 12 (adjData adj946) (witnessData witness946) = true := Eq.refl true

private theorem scores946 : scoresCheck 12 2 (witnessData witness946) scaled946.toList = true := Eq.refl true

private theorem margin946 : marginCheck 12 (adjData adj946) scaled946.toList = true := Eq.refl true

private def vertices946 : Vector code946.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code946.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code946.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code946.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code946.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code946.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code946.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code946.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code946.extra 4))⟩]

private def edges946 : List (code946.Vertex × code946.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code946.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code946.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code946.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code946.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code946.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code946.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code946.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code946.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code946.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code946.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code946.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code946.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code946.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code946.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code946.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code946.extra 4))⟩, Sum.inl 3)]

private theorem increasing946 : MostafaCompact.increasing (vertices946.toList.map (vertexKey code946)) = true := Eq.refl true

private theorem verticesChecked946 : (letI := codeOrder code946; vertexVector code946.Vertex) = vertices946 :=
  vertexVector_of_increasing code946 vertices946 increasing946

private theorem edgesChecked946 : ((orderedEdges code946) == edges946) = true := Eq.refl true

private theorem adjRaw946 : ((predecessorsFrom code946 vertices946 edges946).toList == adj946.toList) = true := Eq.refl true

private theorem adjChecked946 : (letI := codeOrder code946; indexedPredecessors code946.graph) = adj946 := by
  rw [← predecessorsFrom_eq, verticesChecked946, beq_iff_eq.mp edgesChecked946]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw946)

private theorem serial946 : serialCode code946 = [18, 290, 307, 560, 561] := Eq.refl [18, 290, 307, 560, 561]

private theorem decoded946 : decodeKey 4 [18, 290, 307, 560, 561] = some code946 := by
  rw [← serial946]
  exact decodeKey_serial code946 (by decide) (by decide +kernel)

private def code947 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 0, 0, 5].get⟩

private def adj947 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [4, 5, 6], [1, 6], [2, 5, 7], [2, 4, 11], [2, 3], [4, 8], [7, 9], [8, 10], [9, 11], [5, 10]]

private def witness947 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (5, 1), (3, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (4, 1), (2, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (3, 1), (3, 1), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (1, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled947 : Vector Nat 12 := #v[0, 20, 56, 36, 31, 31, 48, 21, 11, 6, 11, 21]

private theorem bfs947 : bfsCheck 12 (adjData adj947) (witnessData witness947) = true := Eq.refl true

private theorem scores947 : scoresCheck 12 2 (witnessData witness947) scaled947.toList = true := Eq.refl true

private theorem margin947 : marginCheck 12 (adjData adj947) scaled947.toList = true := Eq.refl true

private def vertices947 : Vector code947.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code947.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code947.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code947.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code947.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code947.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code947.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code947.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code947.extra 4))⟩]

private def edges947 : List (code947.Vertex × code947.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code947.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code947.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code947.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code947.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code947.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code947.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code947.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code947.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code947.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code947.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code947.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code947.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code947.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code947.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code947.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code947.extra 4))⟩, Sum.inl 3)]

private theorem increasing947 : MostafaCompact.increasing (vertices947.toList.map (vertexKey code947)) = true := Eq.refl true

private theorem verticesChecked947 : (letI := codeOrder code947; vertexVector code947.Vertex) = vertices947 :=
  vertexVector_of_increasing code947 vertices947 increasing947

private theorem edgesChecked947 : ((orderedEdges code947) == edges947) = true := Eq.refl true

private theorem adjRaw947 : ((predecessorsFrom code947 vertices947 edges947).toList == adj947.toList) = true := Eq.refl true

private theorem adjChecked947 : (letI := codeOrder code947; indexedPredecessors code947.graph) = adj947 := by
  rw [← predecessorsFrom_eq, verticesChecked947, beq_iff_eq.mp edgesChecked947]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw947)

private theorem serial947 : serialCode code947 = [19, 288, 304, 560, 565] := Eq.refl [19, 288, 304, 560, 565]

private theorem decoded947 : decodeKey 4 [19, 288, 304, 560, 565] = some code947 := by
  rw [← serial947]
  exact decodeKey_serial code947 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 936).take 12 = [[18, 289, 305, 560, 564], [18, 289, 305, 561, 563], [18, 289, 305, 562, 562], [18, 289, 306, 560, 563], [18, 289, 306, 561, 562], [18, 289, 307, 560, 562], [18, 289, 307, 561, 561], [18, 289, 308, 560, 561], [18, 290, 306, 560, 562], [18, 290, 306, 561, 561], [18, 290, 307, 560, 561], [19, 288, 304, 560, 565]] :=
  Eq.refl [[18, 289, 305, 560, 564], [18, 289, 305, 561, 563], [18, 289, 305, 562, 562], [18, 289, 306, 560, 563], [18, 289, 306, 561, 562], [18, 289, 307, 560, 562], [18, 289, 307, 561, 561], [18, 289, 308, 560, 561], [18, 290, 306, 560, 562], [18, 290, 306, 561, 561], [18, 290, 307, 560, 561], [19, 288, 304, 560, 565]]

theorem slice936 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 936 12 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded936 (MostafaFinal.strict_of_compact code936 adj936 witness936
    scaled936 2 adjChecked936.symm bfs936 scores936 margin936)
  (scoresOn_cons decoded937 (MostafaFinal.strict_of_compact code937 adj937 witness937
    scaled937 6 adjChecked937.symm bfs937 scores937 margin937)
  (scoresOn_cons decoded938 (MostafaFinal.strict_of_compact code938 adj938 witness938
    scaled938 2 adjChecked938.symm bfs938 scores938 margin938)
  (scoresOn_cons decoded939 (MostafaFinal.strict_of_compact code939 adj939 witness939
    scaled939 2 adjChecked939.symm bfs939 scores939 margin939)
  (scoresOn_cons decoded940 (MostafaFinal.strict_of_compact code940 adj940 witness940
    scaled940 2 adjChecked940.symm bfs940 scores940 margin940)
  (scoresOn_cons decoded941 (MostafaFinal.strict_of_compact code941 adj941 witness941
    scaled941 2 adjChecked941.symm bfs941 scores941 margin941)
  (scoresOn_cons decoded942 (MostafaFinal.strict_of_compact code942 adj942 witness942
    scaled942 6 adjChecked942.symm bfs942 scores942 margin942)
  (scoresOn_cons decoded943 (MostafaFinal.strict_of_compact code943 adj943 witness943
    scaled943 2 adjChecked943.symm bfs943 scores943 margin943)
  (scoresOn_cons decoded944 (MostafaFinal.strict_of_compact code944 adj944 witness944
    scaled944 2 adjChecked944.symm bfs944 scores944 margin944)
  (scoresOn_cons decoded945 (MostafaFinal.strict_of_compact code945 adj945 witness945
    scaled945 6 adjChecked945.symm bfs945 scores945 margin945)
  (scoresOn_cons decoded946 (MostafaFinal.strict_of_compact code946 adj946 witness946
    scaled946 2 adjChecked946.symm bfs946 scores946 margin946)
  (scoresOn_cons decoded947 (MostafaFinal.strict_of_compact code947 adj947 witness947
    scaled947 2 adjChecked947.symm bfs947 scores947 margin947)
  (scoresOn_nil 4)))))))))))))

end Orbit4At936N12Extra
