/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From0600/Orbit4At948N12Extra
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 948 through 959. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At948N12Extra

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code948 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 0, 1, 4].get⟩

private def adj948 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [4, 5, 6], [1, 6], [2, 7, 8], [2, 7, 11], [2, 3], [4, 5], [4, 9], [8, 10], [9, 11], [5, 10]]

private def witness948 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (5, 1), (3, 1), (6, 2), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (4, 1), (2, 1), (5, 2), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (1, 1), (2, 2), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (1, 1), (4, 2), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 2), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 2), (0, 1), (2, 1), (1, 1), (3, 2), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 2), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 2), (5, 2), (2, 2), (4, 2), (1, 1), (1, 1), (3, 2), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 2), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (3, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 2), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled948 : Vector Nat 12 := #v[0, 20, 59, 36, 31, 31, 48, 3, 16, 6, 6, 16]

private theorem bfs948 : bfsCheck 12 (adjData adj948) (witnessData witness948) = true := Eq.refl true

private theorem scores948 : scoresCheck 12 2 (witnessData witness948) scaled948.toList = true := Eq.refl true

private theorem margin948 : marginCheck 12 (adjData adj948) scaled948.toList = true := Eq.refl true

private def vertices948 : Vector code948.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code948.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code948.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code948.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code948.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code948.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code948.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code948.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code948.extra 4))⟩]

private def edges948 : List (code948.Vertex × code948.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code948.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code948.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code948.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code948.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code948.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code948.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code948.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code948.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code948.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code948.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code948.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code948.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code948.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code948.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code948.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code948.extra 4))⟩, Sum.inl 3)]

private theorem increasing948 : MostafaCompact.increasing (vertices948.toList.map (vertexKey code948)) = true := Eq.refl true

private theorem verticesChecked948 : (letI := codeOrder code948; vertexVector code948.Vertex) = vertices948 :=
  vertexVector_of_increasing code948 vertices948 increasing948

private theorem edgesChecked948 : ((orderedEdges code948) == edges948) = true := Eq.refl true

private theorem adjRaw948 : ((predecessorsFrom code948 vertices948 edges948).toList == adj948.toList) = true := Eq.refl true

private theorem adjChecked948 : (letI := codeOrder code948; indexedPredecessors code948.graph) = adj948 := by
  rw [← predecessorsFrom_eq, verticesChecked948, beq_iff_eq.mp edgesChecked948]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw948)

private theorem serial948 : serialCode code948 = [19, 288, 304, 561, 564] := Eq.refl [19, 288, 304, 561, 564]

private theorem decoded948 : decodeKey 4 [19, 288, 304, 561, 564] = some code948 := by
  rw [← serial948]
  exact decodeKey_serial code948 (by decide) (by decide +kernel)

private def code949 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 0, 2, 3].get⟩

private def adj949 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [4, 5, 6], [1, 6], [2, 7, 9], [2, 8, 11], [2, 3], [4, 8], [5, 7], [4, 10], [9, 11], [5, 10]]

private def witness949 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (5, 1), (3, 1), (6, 1), (6, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (4, 1), (2, 1), (5, 1), (5, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (1, 1), (4, 1), (4, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 1), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 1), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (1, 1), (3, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 2), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (2, 1), (2, 1), (4, 2), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 2), (1, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled949 : Vector Nat 12 := #v[0, 20, 60, 36, 32, 32, 48, 4, 4, 10, 4, 10]

private theorem bfs949 : bfsCheck 12 (adjData adj949) (witnessData witness949) = true := Eq.refl true

private theorem scores949 : scoresCheck 12 2 (witnessData witness949) scaled949.toList = true := Eq.refl true

private theorem margin949 : marginCheck 12 (adjData adj949) scaled949.toList = true := Eq.refl true

private def vertices949 : Vector code949.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code949.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code949.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code949.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code949.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code949.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code949.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code949.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code949.extra 4))⟩]

private def edges949 : List (code949.Vertex × code949.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code949.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code949.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code949.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code949.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code949.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code949.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code949.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code949.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code949.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code949.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code949.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code949.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code949.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code949.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code949.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code949.extra 4))⟩, Sum.inl 3)]

private theorem increasing949 : MostafaCompact.increasing (vertices949.toList.map (vertexKey code949)) = true := Eq.refl true

private theorem verticesChecked949 : (letI := codeOrder code949; vertexVector code949.Vertex) = vertices949 :=
  vertexVector_of_increasing code949 vertices949 increasing949

private theorem edgesChecked949 : ((orderedEdges code949) == edges949) = true := Eq.refl true

private theorem adjRaw949 : ((predecessorsFrom code949 vertices949 edges949).toList == adj949.toList) = true := Eq.refl true

private theorem adjChecked949 : (letI := codeOrder code949; indexedPredecessors code949.graph) = adj949 := by
  rw [← predecessorsFrom_eq, verticesChecked949, beq_iff_eq.mp edgesChecked949]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw949)

private theorem serial949 : serialCode code949 = [19, 288, 304, 562, 563] := Eq.refl [19, 288, 304, 562, 563]

private theorem decoded949 : decodeKey 4 [19, 288, 304, 562, 563] = some code949 := by
  rw [← serial949]
  exact decodeKey_serial code949 (by decide) (by decide +kernel)

private def code950 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 1, 0, 4].get⟩

private def adj950 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 5, 8], [4, 7, 11], [2, 3], [2, 5], [4, 9], [8, 10], [9, 11], [5, 10]]

private def witness950 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (6, 2), (3, 1), (5, 1), (6, 1), (7, 1), (8, 3), (7, 2)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (5, 2), (2, 1), (4, 1), (5, 1), (6, 1), (7, 3), (6, 2)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 2), (1, 1), (1, 1), (2, 1), (3, 1), (4, 3), (3, 2)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 2), (1, 1), (3, 1), (4, 1), (5, 1), (6, 3), (5, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 2), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 2), (5, 2), (2, 2), (4, 2), (1, 1), (0, 1), (3, 2), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (0, 1), (2, 1), (3, 1), (4, 1), (5, 3), (4, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 2), (1, 1), (2, 1), (0, 1), (3, 2), (4, 3), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (3, 2), (4, 1), (4, 3), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 3), (7, 3), (4, 3), (6, 3), (3, 2), (2, 1), (5, 3), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (2, 1), (1, 1), (4, 2), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled950 : Vector Nat 12 := #v[0, 60, 176, 108, 132, 84, 144, 40, 56, 22, 14, 40]

private theorem bfs950 : bfsCheck 12 (adjData adj950) (witnessData witness950) = true := Eq.refl true

private theorem scores950 : scoresCheck 12 6 (witnessData witness950) scaled950.toList = true := Eq.refl true

private theorem margin950 : marginCheck 12 (adjData adj950) scaled950.toList = true := Eq.refl true

private def vertices950 : Vector code950.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code950.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code950.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code950.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code950.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code950.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code950.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code950.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code950.extra 4))⟩]

private def edges950 : List (code950.Vertex × code950.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code950.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code950.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code950.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code950.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code950.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code950.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code950.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code950.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code950.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code950.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code950.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code950.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code950.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code950.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code950.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code950.extra 4))⟩, Sum.inl 3)]

private theorem increasing950 : MostafaCompact.increasing (vertices950.toList.map (vertexKey code950)) = true := Eq.refl true

private theorem verticesChecked950 : (letI := codeOrder code950; vertexVector code950.Vertex) = vertices950 :=
  vertexVector_of_increasing code950 vertices950 increasing950

private theorem edgesChecked950 : ((orderedEdges code950) == edges950) = true := Eq.refl true

private theorem adjRaw950 : ((predecessorsFrom code950 vertices950 edges950).toList == adj950.toList) = true := Eq.refl true

private theorem adjChecked950 : (letI := codeOrder code950; indexedPredecessors code950.graph) = adj950 := by
  rw [← predecessorsFrom_eq, verticesChecked950, beq_iff_eq.mp edgesChecked950]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw950)

private theorem serial950 : serialCode code950 = [19, 288, 305, 560, 564] := Eq.refl [19, 288, 305, 560, 564]

private theorem decoded950 : decodeKey 4 [19, 288, 305, 560, 564] = some code950 := by
  rw [← serial950]
  exact decodeKey_serial code950 (by decide) (by decide +kernel)

private def code951 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 1, 1, 3].get⟩

private def adj951 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 8, 9], [7, 8, 11], [2, 3], [2, 5], [4, 5], [4, 10], [9, 11], [5, 10]]

private def witness951 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (6, 1), (3, 1), (5, 1), (6, 1), (6, 1), (7, 1), (7, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (5, 1), (2, 1), (4, 1), (5, 1), (5, 1), (6, 1), (6, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (1, 1), (3, 1), (4, 1), (4, 1), (5, 1), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (0, 1), (3, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (0, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 2), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (2, 1), (4, 1), (3, 1), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (3, 2), (1, 1), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled951 : Vector Nat 12 := #v[0, 20, 60, 36, 36, 20, 48, 20, 4, 14, 4, 6]

private theorem bfs951 : bfsCheck 12 (adjData adj951) (witnessData witness951) = true := Eq.refl true

private theorem scores951 : scoresCheck 12 2 (witnessData witness951) scaled951.toList = true := Eq.refl true

private theorem margin951 : marginCheck 12 (adjData adj951) scaled951.toList = true := Eq.refl true

private def vertices951 : Vector code951.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code951.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code951.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code951.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code951.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code951.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code951.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code951.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code951.extra 4))⟩]

private def edges951 : List (code951.Vertex × code951.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code951.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code951.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code951.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code951.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code951.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code951.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code951.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code951.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code951.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code951.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code951.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code951.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code951.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code951.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code951.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code951.extra 4))⟩, Sum.inl 3)]

private theorem increasing951 : MostafaCompact.increasing (vertices951.toList.map (vertexKey code951)) = true := Eq.refl true

private theorem verticesChecked951 : (letI := codeOrder code951; vertexVector code951.Vertex) = vertices951 :=
  vertexVector_of_increasing code951 vertices951 increasing951

private theorem edgesChecked951 : ((orderedEdges code951) == edges951) = true := Eq.refl true

private theorem adjRaw951 : ((predecessorsFrom code951 vertices951 edges951).toList == adj951.toList) = true := Eq.refl true

private theorem adjChecked951 : (letI := codeOrder code951; indexedPredecessors code951.graph) = adj951 := by
  rw [← predecessorsFrom_eq, verticesChecked951, beq_iff_eq.mp edgesChecked951]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw951)

private theorem serial951 : serialCode code951 = [19, 288, 305, 561, 563] := Eq.refl [19, 288, 305, 561, 563]

private theorem decoded951 : decodeKey 4 [19, 288, 305, 561, 563] = some code951 := by
  rw [← serial951]
  exact decodeKey_serial code951 (by decide) (by decide +kernel)

private def code952 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 1, 2, 2].get⟩

private def adj952 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 8, 10], [7, 9, 11], [2, 3], [2, 5], [4, 9], [5, 8], [4, 11], [5, 10]]

private def witness952 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (6, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (7, 2)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (5, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (6, 2)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 2)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (3, 3), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 3), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 2), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (2, 1), (1, 1), (4, 2), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 2), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (2, 1), (1, 1), (4, 2), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled952 : Vector Nat 12 := #v[0, 60, 182, 108, 108, 60, 144, 62, 26, 14, 26, 14]

private theorem bfs952 : bfsCheck 12 (adjData adj952) (witnessData witness952) = true := Eq.refl true

private theorem scores952 : scoresCheck 12 6 (witnessData witness952) scaled952.toList = true := Eq.refl true

private theorem margin952 : marginCheck 12 (adjData adj952) scaled952.toList = true := Eq.refl true

private def vertices952 : Vector code952.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code952.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code952.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code952.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code952.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code952.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code952.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code952.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code952.extra 4))⟩]

private def edges952 : List (code952.Vertex × code952.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code952.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code952.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code952.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code952.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code952.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code952.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code952.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code952.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code952.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code952.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code952.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code952.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code952.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code952.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code952.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code952.extra 4))⟩, Sum.inl 3)]

private theorem increasing952 : MostafaCompact.increasing (vertices952.toList.map (vertexKey code952)) = true := Eq.refl true

private theorem verticesChecked952 : (letI := codeOrder code952; vertexVector code952.Vertex) = vertices952 :=
  vertexVector_of_increasing code952 vertices952 increasing952

private theorem edgesChecked952 : ((orderedEdges code952) == edges952) = true := Eq.refl true

private theorem adjRaw952 : ((predecessorsFrom code952 vertices952 edges952).toList == adj952.toList) = true := Eq.refl true

private theorem adjChecked952 : (letI := codeOrder code952; indexedPredecessors code952.graph) = adj952 := by
  rw [← predecessorsFrom_eq, verticesChecked952, beq_iff_eq.mp edgesChecked952]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw952)

private theorem serial952 : serialCode code952 = [19, 288, 305, 562, 562] := Eq.refl [19, 288, 305, 562, 562]

private theorem decoded952 : decodeKey 4 [19, 288, 305, 562, 562] = some code952 := by
  rw [← serial952]
  exact decodeKey_serial code952 (by decide) (by decide +kernel)

private def code953 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 2, 0, 3].get⟩

private def adj953 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 5, 9], [4, 8, 11], [2, 3], [2, 8], [5, 7], [4, 10], [9, 11], [5, 10]]

private def witness953 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (6, 1), (3, 1), (5, 1), (6, 1), (6, 1), (7, 1), (7, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (5, 1), (2, 1), (4, 1), (5, 1), (5, 1), (6, 1), (6, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (1, 1), (3, 1), (4, 1), (4, 1), (5, 1), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (0, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (1, 1), (3, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (2, 1), (4, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled953 : Vector Nat 12 := #v[0, 20, 61, 36, 47, 23, 48, 10, 5, 13, 2, 5]

private theorem bfs953 : bfsCheck 12 (adjData adj953) (witnessData witness953) = true := Eq.refl true

private theorem scores953 : scoresCheck 12 2 (witnessData witness953) scaled953.toList = true := Eq.refl true

private theorem margin953 : marginCheck 12 (adjData adj953) scaled953.toList = true := Eq.refl true

private def vertices953 : Vector code953.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code953.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code953.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code953.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code953.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code953.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code953.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code953.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code953.extra 4))⟩]

private def edges953 : List (code953.Vertex × code953.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code953.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code953.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code953.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code953.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code953.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code953.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code953.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code953.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code953.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code953.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code953.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code953.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code953.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code953.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code953.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code953.extra 4))⟩, Sum.inl 3)]

private theorem increasing953 : MostafaCompact.increasing (vertices953.toList.map (vertexKey code953)) = true := Eq.refl true

private theorem verticesChecked953 : (letI := codeOrder code953; vertexVector code953.Vertex) = vertices953 :=
  vertexVector_of_increasing code953 vertices953 increasing953

private theorem edgesChecked953 : ((orderedEdges code953) == edges953) = true := Eq.refl true

private theorem adjRaw953 : ((predecessorsFrom code953 vertices953 edges953).toList == adj953.toList) = true := Eq.refl true

private theorem adjChecked953 : (letI := codeOrder code953; indexedPredecessors code953.graph) = adj953 := by
  rw [← predecessorsFrom_eq, verticesChecked953, beq_iff_eq.mp edgesChecked953]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw953)

private theorem serial953 : serialCode code953 = [19, 288, 306, 560, 563] := Eq.refl [19, 288, 306, 560, 563]

private theorem decoded953 : decodeKey 4 [19, 288, 306, 560, 563] = some code953 := by
  rw [← serial953]
  exact decodeKey_serial code953 (by decide) (by decide +kernel)

private def code954 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 2, 1, 2].get⟩

private def adj954 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 9, 10], [8, 9, 11], [2, 3], [2, 8], [5, 7], [4, 5], [4, 11], [5, 10]]

private def witness954 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (7, 2), (3, 1), (5, 1), (6, 1), (6, 1), (6, 1), (7, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (6, 2), (2, 1), (4, 1), (5, 1), (5, 1), (5, 1), (6, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (3, 2), (1, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (5, 2), (1, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 2), (1, 1), (1, 1), (2, 1)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (2, 1), (0, 1), (4, 2), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (4, 2), (0, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 2), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 2), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (1, 1), (3, 1), (3, 2), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled954 : Vector Nat 12 := #v[0, 20, 62, 36, 40, 12, 48, 16, 10, 8, 12, 4]

private theorem bfs954 : bfsCheck 12 (adjData adj954) (witnessData witness954) = true := Eq.refl true

private theorem scores954 : scoresCheck 12 2 (witnessData witness954) scaled954.toList = true := Eq.refl true

private theorem margin954 : marginCheck 12 (adjData adj954) scaled954.toList = true := Eq.refl true

private def vertices954 : Vector code954.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code954.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code954.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code954.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code954.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code954.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code954.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code954.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code954.extra 4))⟩]

private def edges954 : List (code954.Vertex × code954.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code954.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code954.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code954.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code954.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code954.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code954.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code954.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code954.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code954.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code954.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code954.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code954.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code954.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code954.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code954.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code954.extra 4))⟩, Sum.inl 3)]

private theorem increasing954 : MostafaCompact.increasing (vertices954.toList.map (vertexKey code954)) = true := Eq.refl true

private theorem verticesChecked954 : (letI := codeOrder code954; vertexVector code954.Vertex) = vertices954 :=
  vertexVector_of_increasing code954 vertices954 increasing954

private theorem edgesChecked954 : ((orderedEdges code954) == edges954) = true := Eq.refl true

private theorem adjRaw954 : ((predecessorsFrom code954 vertices954 edges954).toList == adj954.toList) = true := Eq.refl true

private theorem adjChecked954 : (letI := codeOrder code954; indexedPredecessors code954.graph) = adj954 := by
  rw [← predecessorsFrom_eq, verticesChecked954, beq_iff_eq.mp edgesChecked954]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw954)

private theorem serial954 : serialCode code954 = [19, 288, 306, 561, 562] := Eq.refl [19, 288, 306, 561, 562]

private theorem decoded954 : decodeKey 4 [19, 288, 306, 561, 562] = some code954 := by
  rw [← serial954]
  exact decodeKey_serial code954 (by decide) (by decide +kernel)

private def code955 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 3, 0, 2].get⟩

private def adj955 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 5, 10], [4, 9, 11], [2, 3], [2, 8], [7, 9], [5, 8], [4, 11], [5, 10]]

private def witness955 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (6, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (7, 2)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (5, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (6, 2)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 2)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 2)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (0, 1), (3, 1), (3, 2), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 3)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 2), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (4, 3), (3, 1)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (2, 1), (1, 1), (4, 2), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 2), (3, 1), (3, 1), (4, 3), (3, 2), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (2, 2), (1, 1), (4, 2), (4, 3), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled955 : Vector Nat 12 := #v[0, 60, 192, 108, 128, 68, 144, 50, 26, 24, 20, 8]

private theorem bfs955 : bfsCheck 12 (adjData adj955) (witnessData witness955) = true := Eq.refl true

private theorem scores955 : scoresCheck 12 6 (witnessData witness955) scaled955.toList = true := Eq.refl true

private theorem margin955 : marginCheck 12 (adjData adj955) scaled955.toList = true := Eq.refl true

private def vertices955 : Vector code955.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code955.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code955.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code955.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code955.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code955.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code955.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code955.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code955.extra 4))⟩]

private def edges955 : List (code955.Vertex × code955.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code955.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code955.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code955.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code955.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code955.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code955.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code955.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code955.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code955.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code955.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code955.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code955.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code955.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code955.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code955.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code955.extra 4))⟩, Sum.inl 3)]

private theorem increasing955 : MostafaCompact.increasing (vertices955.toList.map (vertexKey code955)) = true := Eq.refl true

private theorem verticesChecked955 : (letI := codeOrder code955; vertexVector code955.Vertex) = vertices955 :=
  vertexVector_of_increasing code955 vertices955 increasing955

private theorem edgesChecked955 : ((orderedEdges code955) == edges955) = true := Eq.refl true

private theorem adjRaw955 : ((predecessorsFrom code955 vertices955 edges955).toList == adj955.toList) = true := Eq.refl true

private theorem adjChecked955 : (letI := codeOrder code955; indexedPredecessors code955.graph) = adj955 := by
  rw [← predecessorsFrom_eq, verticesChecked955, beq_iff_eq.mp edgesChecked955]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw955)

private theorem serial955 : serialCode code955 = [19, 288, 307, 560, 562] := Eq.refl [19, 288, 307, 560, 562]

private theorem decoded955 : decodeKey 4 [19, 288, 307, 560, 562] = some code955 := by
  rw [← serial955]
  exact decodeKey_serial code955 (by decide) (by decide +kernel)

private def code956 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 3, 1, 1].get⟩

private def adj956 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 10, 11], [9, 10, 11], [2, 3], [2, 8], [7, 9], [5, 8], [4, 5], [4, 5]]

private def witness956 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (7, 2), (3, 1), (5, 1), (6, 1), (7, 1), (6, 1), (6, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (6, 2), (2, 1), (4, 1), (5, 1), (6, 1), (5, 1), (5, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (3, 2), (1, 1), (1, 1), (2, 1), (3, 1), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (5, 2), (1, 1), (3, 1), (4, 1), (5, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 2), (2, 1), (2, 1), (3, 1), (3, 2), (1, 1), (1, 1)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (2, 2), (0, 1), (4, 2), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (4, 2), (0, 1), (2, 1), (3, 1), (4, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (3, 2), (1, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (1, 1), (3, 1), (3, 1), (3, 1), (2, 1), (0, 1), (2, 2)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (1, 1), (3, 1), (3, 1), (3, 1), (2, 1), (2, 2), (0, 1)]]

private def scaled956 : Vector Nat 12 := #v[0, 20, 64, 36, 35, 11, 48, 22, 14, 8, 7, 7]

private theorem bfs956 : bfsCheck 12 (adjData adj956) (witnessData witness956) = true := Eq.refl true

private theorem scores956 : scoresCheck 12 2 (witnessData witness956) scaled956.toList = true := Eq.refl true

private theorem margin956 : marginCheck 12 (adjData adj956) scaled956.toList = true := Eq.refl true

private def vertices956 : Vector code956.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code956.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code956.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code956.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code956.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code956.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code956.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code956.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code956.extra 4))⟩]

private def edges956 : List (code956.Vertex × code956.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code956.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code956.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code956.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code956.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code956.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code956.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code956.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code956.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code956.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code956.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code956.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code956.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code956.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code956.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code956.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code956.extra 4))⟩, Sum.inl 3)]

private theorem increasing956 : MostafaCompact.increasing (vertices956.toList.map (vertexKey code956)) = true := Eq.refl true

private theorem verticesChecked956 : (letI := codeOrder code956; vertexVector code956.Vertex) = vertices956 :=
  vertexVector_of_increasing code956 vertices956 increasing956

private theorem edgesChecked956 : ((orderedEdges code956) == edges956) = true := Eq.refl true

private theorem adjRaw956 : ((predecessorsFrom code956 vertices956 edges956).toList == adj956.toList) = true := Eq.refl true

private theorem adjChecked956 : (letI := codeOrder code956; indexedPredecessors code956.graph) = adj956 := by
  rw [← predecessorsFrom_eq, verticesChecked956, beq_iff_eq.mp edgesChecked956]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw956)

private theorem serial956 : serialCode code956 = [19, 288, 307, 561, 561] := Eq.refl [19, 288, 307, 561, 561]

private theorem decoded956 : decodeKey 4 [19, 288, 307, 561, 561] = some code956 := by
  rw [← serial956]
  exact decodeKey_serial code956 (by decide) (by decide +kernel)

private def code957 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 4, 0, 1].get⟩

private def adj957 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 5, 11], [4, 10, 11], [2, 3], [2, 8], [7, 9], [8, 10], [5, 9], [4, 5]]

private def witness957 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (6, 1), (3, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (5, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (0, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 2)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (3, 1), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (1, 1), (3, 1), (3, 1), (4, 2), (3, 1), (2, 1), (0, 1)]]

private def scaled957 : Vector Nat 12 := #v[0, 20, 65, 36, 35, 19, 48, 23, 14, 7, 9, 0]

private theorem bfs957 : bfsCheck 12 (adjData adj957) (witnessData witness957) = true := Eq.refl true

private theorem scores957 : scoresCheck 12 2 (witnessData witness957) scaled957.toList = true := Eq.refl true

private theorem margin957 : marginCheck 12 (adjData adj957) scaled957.toList = true := Eq.refl true

private def vertices957 : Vector code957.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code957.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code957.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code957.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code957.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code957.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code957.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code957.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code957.extra 4))⟩]

private def edges957 : List (code957.Vertex × code957.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code957.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code957.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code957.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code957.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code957.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code957.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code957.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code957.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code957.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code957.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code957.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code957.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code957.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code957.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code957.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code957.extra 4))⟩, Sum.inl 3)]

private theorem increasing957 : MostafaCompact.increasing (vertices957.toList.map (vertexKey code957)) = true := Eq.refl true

private theorem verticesChecked957 : (letI := codeOrder code957; vertexVector code957.Vertex) = vertices957 :=
  vertexVector_of_increasing code957 vertices957 increasing957

private theorem edgesChecked957 : ((orderedEdges code957) == edges957) = true := Eq.refl true

private theorem adjRaw957 : ((predecessorsFrom code957 vertices957 edges957).toList == adj957.toList) = true := Eq.refl true

private theorem adjChecked957 : (letI := codeOrder code957; indexedPredecessors code957.graph) = adj957 := by
  rw [← predecessorsFrom_eq, verticesChecked957, beq_iff_eq.mp edgesChecked957]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw957)

private theorem serial957 : serialCode code957 = [19, 288, 308, 560, 561] := Eq.refl [19, 288, 308, 560, 561]

private theorem decoded957 : decodeKey 4 [19, 288, 308, 560, 561] = some code957 := by
  rw [← serial957]
  exact decodeKey_serial code957 (by decide) (by decide +kernel)

private def code958 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 1, 1, 0, 3].get⟩

private def adj958 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [5, 7, 8], [1, 7], [5, 6, 9], [2, 4], [4, 8, 11], [2, 3], [2, 6], [4, 10], [9, 11], [6, 10]]

private def witness958 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 1), (5, 1), (6, 1), (3, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (4, 1), (5, 1), (2, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (3, 1), (4, 1), (1, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (2, 1), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (2, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (2, 1), (3, 1), (2, 1), (5, 2), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (3, 1), (1, 1), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled958 : Vector Nat 12 := #v[0, 20, 58, 36, 27, 25, 27, 48, 25, 9, 2, 9]

private theorem bfs958 : bfsCheck 12 (adjData adj958) (witnessData witness958) = true := Eq.refl true

private theorem scores958 : scoresCheck 12 2 (witnessData witness958) scaled958.toList = true := Eq.refl true

private theorem margin958 : marginCheck 12 (adjData adj958) scaled958.toList = true := Eq.refl true

private def vertices958 : Vector code958.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code958.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code958.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code958.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code958.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code958.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code958.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code958.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code958.extra 4))⟩]

private def edges958 : List (code958.Vertex × code958.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code958.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code958.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code958.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code958.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code958.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code958.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code958.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code958.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code958.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code958.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code958.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code958.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code958.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code958.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code958.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code958.extra 4))⟩, Sum.inl 3)]

private theorem increasing958 : MostafaCompact.increasing (vertices958.toList.map (vertexKey code958)) = true := Eq.refl true

private theorem verticesChecked958 : (letI := codeOrder code958; vertexVector code958.Vertex) = vertices958 :=
  vertexVector_of_increasing code958 vertices958 increasing958

private theorem edgesChecked958 : ((orderedEdges code958) == edges958) = true := Eq.refl true

private theorem adjRaw958 : ((predecessorsFrom code958 vertices958 edges958).toList == adj958.toList) = true := Eq.refl true

private theorem adjChecked958 : (letI := codeOrder code958; indexedPredecessors code958.graph) = adj958 := by
  rw [← predecessorsFrom_eq, verticesChecked958, beq_iff_eq.mp edgesChecked958]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw958)

private theorem serial958 : serialCode code958 = [19, 289, 305, 560, 563] := Eq.refl [19, 289, 305, 560, 563]

private theorem decoded958 : decodeKey 4 [19, 289, 305, 560, 563] = some code958 := by
  rw [← serial958]
  exact decodeKey_serial code958 (by decide) (by decide +kernel)

private def code959 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 1, 1, 1, 2].get⟩

private def adj959 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [5, 7, 8], [1, 7], [5, 9, 10], [2, 4], [8, 9, 11], [2, 3], [2, 6], [4, 6], [4, 11], [6, 10]]

private def witness959 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 1), (5, 1), (6, 1), (3, 1), (5, 1), (7, 2), (7, 1), (7, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (4, 1), (5, 1), (2, 1), (4, 1), (6, 2), (6, 1), (6, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (3, 2), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (3, 1), (4, 1), (1, 1), (3, 1), (5, 2), (5, 1), (5, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 2), (1, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (3, 2), (2, 1), (2, 1), (2, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 2), (0, 1), (3, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (2, 1), (4, 2), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (3, 2), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (2, 1)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (1, 1), (2, 1), (1, 1), (4, 2), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (2, 1), (2, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (3, 1), (1, 1), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled959 : Vector Nat 12 := #v[0, 20, 60, 36, 24, 26, 24, 48, 26, 4, 4, 4]

private theorem bfs959 : bfsCheck 12 (adjData adj959) (witnessData witness959) = true := Eq.refl true

private theorem scores959 : scoresCheck 12 2 (witnessData witness959) scaled959.toList = true := Eq.refl true

private theorem margin959 : marginCheck 12 (adjData adj959) scaled959.toList = true := Eq.refl true

private def vertices959 : Vector code959.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code959.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code959.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code959.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code959.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code959.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code959.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code959.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code959.extra 4))⟩]

private def edges959 : List (code959.Vertex × code959.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code959.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code959.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code959.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code959.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code959.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code959.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code959.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code959.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code959.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code959.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code959.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code959.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code959.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code959.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code959.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code959.extra 4))⟩, Sum.inl 3)]

private theorem increasing959 : MostafaCompact.increasing (vertices959.toList.map (vertexKey code959)) = true := Eq.refl true

private theorem verticesChecked959 : (letI := codeOrder code959; vertexVector code959.Vertex) = vertices959 :=
  vertexVector_of_increasing code959 vertices959 increasing959

private theorem edgesChecked959 : ((orderedEdges code959) == edges959) = true := Eq.refl true

private theorem adjRaw959 : ((predecessorsFrom code959 vertices959 edges959).toList == adj959.toList) = true := Eq.refl true

private theorem adjChecked959 : (letI := codeOrder code959; indexedPredecessors code959.graph) = adj959 := by
  rw [← predecessorsFrom_eq, verticesChecked959, beq_iff_eq.mp edgesChecked959]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw959)

private theorem serial959 : serialCode code959 = [19, 289, 305, 561, 562] := Eq.refl [19, 289, 305, 561, 562]

private theorem decoded959 : decodeKey 4 [19, 289, 305, 561, 562] = some code959 := by
  rw [← serial959]
  exact decodeKey_serial code959 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 948).take 12 = [[19, 288, 304, 561, 564], [19, 288, 304, 562, 563], [19, 288, 305, 560, 564], [19, 288, 305, 561, 563], [19, 288, 305, 562, 562], [19, 288, 306, 560, 563], [19, 288, 306, 561, 562], [19, 288, 307, 560, 562], [19, 288, 307, 561, 561], [19, 288, 308, 560, 561], [19, 289, 305, 560, 563], [19, 289, 305, 561, 562]] :=
  Eq.refl [[19, 288, 304, 561, 564], [19, 288, 304, 562, 563], [19, 288, 305, 560, 564], [19, 288, 305, 561, 563], [19, 288, 305, 562, 562], [19, 288, 306, 560, 563], [19, 288, 306, 561, 562], [19, 288, 307, 560, 562], [19, 288, 307, 561, 561], [19, 288, 308, 560, 561], [19, 289, 305, 560, 563], [19, 289, 305, 561, 562]]

theorem slice948 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 948 12 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded948 (MostafaFinal.strict_of_compact code948 adj948 witness948
    scaled948 2 adjChecked948.symm bfs948 scores948 margin948)
  (scoresOn_cons decoded949 (MostafaFinal.strict_of_compact code949 adj949 witness949
    scaled949 2 adjChecked949.symm bfs949 scores949 margin949)
  (scoresOn_cons decoded950 (MostafaFinal.strict_of_compact code950 adj950 witness950
    scaled950 6 adjChecked950.symm bfs950 scores950 margin950)
  (scoresOn_cons decoded951 (MostafaFinal.strict_of_compact code951 adj951 witness951
    scaled951 2 adjChecked951.symm bfs951 scores951 margin951)
  (scoresOn_cons decoded952 (MostafaFinal.strict_of_compact code952 adj952 witness952
    scaled952 6 adjChecked952.symm bfs952 scores952 margin952)
  (scoresOn_cons decoded953 (MostafaFinal.strict_of_compact code953 adj953 witness953
    scaled953 2 adjChecked953.symm bfs953 scores953 margin953)
  (scoresOn_cons decoded954 (MostafaFinal.strict_of_compact code954 adj954 witness954
    scaled954 2 adjChecked954.symm bfs954 scores954 margin954)
  (scoresOn_cons decoded955 (MostafaFinal.strict_of_compact code955 adj955 witness955
    scaled955 6 adjChecked955.symm bfs955 scores955 margin955)
  (scoresOn_cons decoded956 (MostafaFinal.strict_of_compact code956 adj956 witness956
    scaled956 2 adjChecked956.symm bfs956 scores956 margin956)
  (scoresOn_cons decoded957 (MostafaFinal.strict_of_compact code957 adj957 witness957
    scaled957 2 adjChecked957.symm bfs957 scores957 margin957)
  (scoresOn_cons decoded958 (MostafaFinal.strict_of_compact code958 adj958 witness958
    scaled958 2 adjChecked958.symm bfs958 scores958 margin958)
  (scoresOn_cons decoded959 (MostafaFinal.strict_of_compact code959 adj959 witness959
    scaled959 2 adjChecked959.symm bfs959 scores959 margin959)
  (scoresOn_nil 4)))))))))))))

end Orbit4At948N12Extra
