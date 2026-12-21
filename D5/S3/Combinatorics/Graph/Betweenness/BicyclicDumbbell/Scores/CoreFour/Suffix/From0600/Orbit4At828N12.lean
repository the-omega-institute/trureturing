/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From0600/Orbit4At828N12
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 828 through 839. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At828N12

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code828 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[4, 0, 1, 1, 1].get⟩

private def adj828 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [4, 7, 8], [1, 6], [2, 9, 10], [7, 9, 10], [3, 8], [2, 5], [2, 6], [4, 5], [4, 5]]

private def witness828 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (7, 1), (3, 1), (6, 1), (4, 1), (7, 1), (7, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (6, 1), (2, 1), (5, 1), (3, 1), (6, 1), (6, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (5, 1), (1, 1), (4, 1), (2, 1), (5, 1), (5, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (2, 2), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (2, 2), (0, 1), (4, 1), (1, 1), (3, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (0, 1), (3, 1), (1, 1), (4, 1), (4, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (1, 1), (4, 1), (2, 1), (3, 1), (0, 1), (2, 2)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (1, 1), (4, 1), (2, 1), (3, 1), (2, 2), (0, 1)]]

private def scaled828 : Vector Nat 11 := #v[0, 18, 52, 32, 25, 5, 42, 12, 48, 1, 1]

private theorem bfs828 : bfsCheck 11 (adjData adj828) (witnessData witness828) = true := Eq.refl true

private theorem scores828 : scoresCheck 11 2 (witnessData witness828) scaled828.toList = true := Eq.refl true

private theorem margin828 : marginCheck 11 (adjData adj828) scaled828.toList = true := Eq.refl true

private def vertices828 : Vector code828.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code828.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code828.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code828.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code828.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code828.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code828.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code828.extra 4))⟩]

private def edges828 : List (code828.Vertex × code828.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code828.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code828.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code828.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code828.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code828.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code828.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code828.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code828.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code828.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code828.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code828.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code828.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code828.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code828.extra 4))⟩, Sum.inl 3)]

private theorem increasing828 : MostafaCompact.increasing (vertices828.toList.map (vertexKey code828)) = true := Eq.refl true

private theorem verticesChecked828 : (letI := codeOrder code828; vertexVector code828.Vertex) = vertices828 :=
  vertexVector_of_increasing code828 vertices828 increasing828

private theorem edgesChecked828 : ((orderedEdges code828) == edges828) = true := Eq.refl true

private theorem adjRaw828 : ((predecessorsFrom code828 vertices828 edges828).toList == adj828.toList) = true := Eq.refl true

private theorem adjChecked828 : (letI := codeOrder code828; indexedPredecessors code828.graph) = adj828 := by
  rw [← predecessorsFrom_eq, verticesChecked828, beq_iff_eq.mp edgesChecked828]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw828)

private theorem serial828 : serialCode code828 = [20, 288, 305, 561, 561] := Eq.refl [20, 288, 305, 561, 561]

private theorem decoded828 : decodeKey 4 [20, 288, 305, 561, 561] = some code828 := by
  rw [← serial828]
  exact decodeKey_serial code828 (by decide) (by decide +kernel)

private def code829 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[4, 0, 2, 0, 1].get⟩

private def adj829 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [4, 7, 9], [1, 6], [2, 5, 10], [4, 8, 10], [3, 9], [2, 8], [5, 7], [2, 6], [4, 5]]

private def witness829 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (7, 1), (3, 1), (6, 1), (7, 1), (4, 1), (7, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (6, 1), (2, 1), (5, 1), (6, 1), (3, 1), (6, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (5, 1), (1, 1), (4, 1), (5, 1), (2, 1), (5, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (0, 1), (4, 1), (2, 1), (1, 1), (3, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (0, 1), (3, 1), (4, 1), (1, 1), (4, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (2, 1), (1, 1), (4, 1), (1, 1), (0, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (0, 1), (3, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (1, 1), (4, 1), (3, 2), (2, 1), (3, 1), (0, 1)]]

private def scaled829 : Vector Nat 11 := #v[0, 18, 53, 32, 25, 5, 42, 12, 3, 48, 0]

private theorem bfs829 : bfsCheck 11 (adjData adj829) (witnessData witness829) = true := Eq.refl true

private theorem scores829 : scoresCheck 11 2 (witnessData witness829) scaled829.toList = true := Eq.refl true

private theorem margin829 : marginCheck 11 (adjData adj829) scaled829.toList = true := Eq.refl true

private def vertices829 : Vector code829.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code829.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code829.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code829.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code829.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code829.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code829.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code829.extra 4))⟩]

private def edges829 : List (code829.Vertex × code829.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code829.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code829.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code829.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code829.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code829.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code829.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code829.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code829.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code829.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code829.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code829.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code829.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code829.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code829.extra 4))⟩, Sum.inl 3)]

private theorem increasing829 : MostafaCompact.increasing (vertices829.toList.map (vertexKey code829)) = true := Eq.refl true

private theorem verticesChecked829 : (letI := codeOrder code829; vertexVector code829.Vertex) = vertices829 :=
  vertexVector_of_increasing code829 vertices829 increasing829

private theorem edgesChecked829 : ((orderedEdges code829) == edges829) = true := Eq.refl true

private theorem adjRaw829 : ((predecessorsFrom code829 vertices829 edges829).toList == adj829.toList) = true := Eq.refl true

private theorem adjChecked829 : (letI := codeOrder code829; indexedPredecessors code829.graph) = adj829 := by
  rw [← predecessorsFrom_eq, verticesChecked829, beq_iff_eq.mp edgesChecked829]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw829)

private theorem serial829 : serialCode code829 = [20, 288, 306, 560, 561] := Eq.refl [20, 288, 306, 560, 561]

private theorem decoded829 : decodeKey 4 [20, 288, 306, 560, 561] = some code829 := by
  rw [← serial829]
  exact decodeKey_serial code829 (by decide) (by decide +kernel)

private def code830 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[4, 1, 1, 0, 1].get⟩

private def adj830 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [5, 8, 9], [1, 7], [5, 6, 10], [2, 4], [4, 8, 10], [3, 9], [2, 6], [2, 7], [4, 6]]

private def witness830 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (7, 1), (6, 1), (7, 1), (3, 1), (6, 1), (4, 1), (8, 2)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (6, 1), (5, 1), (6, 1), (2, 1), (5, 1), (3, 1), (7, 2)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 2)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (5, 1), (4, 1), (5, 1), (1, 1), (4, 1), (2, 1), (6, 2)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (0, 1), (1, 1), (1, 1), (4, 1), (2, 1), (3, 1), (1, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (2, 1), (0, 1), (4, 1), (1, 1), (3, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (4, 1), (3, 1), (4, 1), (0, 1), (3, 1), (1, 1), (5, 2)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (2, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 2)], #v[(8, 2), (7, 2), (3, 2), (6, 2), (1, 1), (2, 1), (1, 1), (5, 2), (2, 1), (4, 2), (0, 1)]]

private def scaled830 : Vector Nat 11 := #v[0, 18, 52, 32, 10, 18, 10, 42, 18, 48, 0]

private theorem bfs830 : bfsCheck 11 (adjData adj830) (witnessData witness830) = true := Eq.refl true

private theorem scores830 : scoresCheck 11 2 (witnessData witness830) scaled830.toList = true := Eq.refl true

private theorem margin830 : marginCheck 11 (adjData adj830) scaled830.toList = true := Eq.refl true

private def vertices830 : Vector code830.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code830.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code830.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code830.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code830.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code830.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code830.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code830.extra 4))⟩]

private def edges830 : List (code830.Vertex × code830.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code830.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code830.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code830.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code830.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code830.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code830.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code830.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code830.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code830.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code830.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code830.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code830.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code830.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code830.extra 4))⟩, Sum.inl 3)]

private theorem increasing830 : MostafaCompact.increasing (vertices830.toList.map (vertexKey code830)) = true := Eq.refl true

private theorem verticesChecked830 : (letI := codeOrder code830; vertexVector code830.Vertex) = vertices830 :=
  vertexVector_of_increasing code830 vertices830 increasing830

private theorem edgesChecked830 : ((orderedEdges code830) == edges830) = true := Eq.refl true

private theorem adjRaw830 : ((predecessorsFrom code830 vertices830 edges830).toList == adj830.toList) = true := Eq.refl true

private theorem adjChecked830 : (letI := codeOrder code830; indexedPredecessors code830.graph) = adj830 := by
  rw [← predecessorsFrom_eq, verticesChecked830, beq_iff_eq.mp edgesChecked830]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw830)

private theorem serial830 : serialCode code830 = [20, 289, 305, 560, 561] := Eq.refl [20, 289, 305, 560, 561]

private theorem decoded830 : decodeKey 4 [20, 289, 305, 560, 561] = some code830 := by
  rw [← serial830]
  exact decodeKey_serial code830 (by decide) (by decide +kernel)

private def code831 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[5, 0, 0, 0, 2].get⟩

private def adj831 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [4, 5, 8], [1, 6], [2, 5, 9], [2, 4, 10], [3, 7], [6, 8], [2, 7], [4, 10], [5, 9]]

private def witness831 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (7, 1), (7, 1), (3, 1), (4, 1), (5, 1), (8, 1), (8, 1)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (6, 1), (6, 1), (2, 1), (3, 1), (4, 1), (7, 1), (7, 1)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (1, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (5, 1), (5, 1), (1, 1), (2, 1), (3, 1), (6, 1), (6, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (0, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 2)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (1, 1), (0, 1), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (4, 1), (0, 1), (1, 1), (2, 1), (5, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (1, 1), (2, 2), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (2, 2), (1, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1)]]

private def scaled831 : Vector Nat 11 := #v[0, 18, 48, 32, 15, 15, 42, 48, 50, 1, 1]

private theorem bfs831 : bfsCheck 11 (adjData adj831) (witnessData witness831) = true := Eq.refl true

private theorem scores831 : scoresCheck 11 2 (witnessData witness831) scaled831.toList = true := Eq.refl true

private theorem margin831 : marginCheck 11 (adjData adj831) scaled831.toList = true := Eq.refl true

private def vertices831 : Vector code831.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code831.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code831.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code831.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code831.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code831.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code831.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code831.extra 4))⟩]

private def edges831 : List (code831.Vertex × code831.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code831.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code831.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code831.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code831.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code831.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code831.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code831.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code831.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code831.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code831.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code831.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code831.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code831.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code831.extra 4))⟩, Sum.inl 3)]

private theorem increasing831 : MostafaCompact.increasing (vertices831.toList.map (vertexKey code831)) = true := Eq.refl true

private theorem verticesChecked831 : (letI := codeOrder code831; vertexVector code831.Vertex) = vertices831 :=
  vertexVector_of_increasing code831 vertices831 increasing831

private theorem edgesChecked831 : ((orderedEdges code831) == edges831) = true := Eq.refl true

private theorem adjRaw831 : ((predecessorsFrom code831 vertices831 edges831).toList == adj831.toList) = true := Eq.refl true

private theorem adjChecked831 : (letI := codeOrder code831; indexedPredecessors code831.graph) = adj831 := by
  rw [← predecessorsFrom_eq, verticesChecked831, beq_iff_eq.mp edgesChecked831]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw831)

private theorem serial831 : serialCode code831 = [21, 288, 304, 560, 562] := Eq.refl [21, 288, 304, 560, 562]

private theorem decoded831 : decodeKey 4 [21, 288, 304, 560, 562] = some code831 := by
  rw [← serial831]
  exact decodeKey_serial code831 (by decide) (by decide +kernel)

private def code832 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[5, 0, 0, 1, 1].get⟩

private def adj832 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [4, 5, 9], [1, 6], [2, 8, 10], [2, 8, 10], [3, 7], [6, 9], [4, 5], [2, 7], [4, 5]]

private def witness832 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (7, 1), (7, 1), (3, 1), (4, 1), (8, 2), (5, 1), (8, 2)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (6, 1), (6, 1), (2, 1), (3, 1), (7, 2), (4, 1), (7, 2)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (1, 1), (1, 1), (3, 1), (2, 1), (2, 2), (1, 1), (2, 2)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (5, 1), (5, 1), (1, 1), (2, 1), (6, 2), (3, 1), (6, 2)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (0, 1), (2, 3), (4, 1), (3, 1), (1, 1), (2, 1), (1, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (2, 3), (0, 1), (4, 1), (3, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (4, 1), (0, 1), (1, 1), (5, 2), (2, 1), (5, 2)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (4, 2), (1, 1), (4, 2)], #v[(8, 2), (7, 2), (2, 2), (6, 2), (1, 1), (1, 1), (5, 2), (4, 2), (0, 1), (3, 2), (2, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (3, 2), (0, 1), (3, 2)], #v[(8, 2), (7, 2), (2, 2), (6, 2), (1, 1), (1, 1), (5, 2), (4, 2), (2, 2), (3, 2), (0, 1)]]

private def scaled832 : Vector Nat 11 := #v[0, 54, 146, 96, 45, 45, 126, 144, 2, 150, 2]

private theorem bfs832 : bfsCheck 11 (adjData adj832) (witnessData witness832) = true := Eq.refl true

private theorem scores832 : scoresCheck 11 6 (witnessData witness832) scaled832.toList = true := Eq.refl true

private theorem margin832 : marginCheck 11 (adjData adj832) scaled832.toList = true := Eq.refl true

private def vertices832 : Vector code832.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code832.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code832.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code832.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code832.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code832.extra 3))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code832.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code832.extra 4))⟩]

private def edges832 : List (code832.Vertex × code832.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code832.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code832.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code832.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code832.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code832.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code832.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code832.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code832.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code832.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code832.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code832.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code832.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code832.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code832.extra 4))⟩, Sum.inl 3)]

private theorem increasing832 : MostafaCompact.increasing (vertices832.toList.map (vertexKey code832)) = true := Eq.refl true

private theorem verticesChecked832 : (letI := codeOrder code832; vertexVector code832.Vertex) = vertices832 :=
  vertexVector_of_increasing code832 vertices832 increasing832

private theorem edgesChecked832 : ((orderedEdges code832) == edges832) = true := Eq.refl true

private theorem adjRaw832 : ((predecessorsFrom code832 vertices832 edges832).toList == adj832.toList) = true := Eq.refl true

private theorem adjChecked832 : (letI := codeOrder code832; indexedPredecessors code832.graph) = adj832 := by
  rw [← predecessorsFrom_eq, verticesChecked832, beq_iff_eq.mp edgesChecked832]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw832)

private theorem serial832 : serialCode code832 = [21, 288, 304, 561, 561] := Eq.refl [21, 288, 304, 561, 561]

private theorem decoded832 : decodeKey 4 [21, 288, 304, 561, 561] = some code832 := by
  rw [← serial832]
  exact decodeKey_serial code832 (by decide) (by decide +kernel)

private def code833 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[5, 0, 1, 0, 1].get⟩

private def adj833 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [4, 7, 9], [1, 6], [2, 5, 10], [4, 7, 10], [3, 8], [2, 5], [6, 9], [2, 8], [4, 5]]

private def witness833 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (7, 1), (8, 2), (3, 1), (7, 1), (4, 1), (5, 1), (8, 1)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (6, 1), (7, 2), (2, 1), (6, 1), (3, 1), (4, 1), (7, 1)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (1, 1), (2, 2), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (5, 1), (6, 2), (1, 1), (5, 1), (2, 1), (3, 1), (6, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (0, 1), (1, 1), (4, 1), (2, 2), (3, 1), (2, 1), (1, 1)], #v[(8, 2), (7, 2), (2, 2), (6, 2), (1, 1), (0, 1), (5, 2), (1, 1), (4, 2), (3, 2), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 2), (0, 1), (4, 1), (1, 1), (2, 1), (5, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (2, 2), (1, 1), (4, 1), (0, 1), (3, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 2), (1, 1), (3, 1), (0, 1), (1, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 2), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (1, 1), (1, 1), (5, 1), (2, 1), (4, 1), (3, 1), (0, 1)]]

private def scaled833 : Vector Nat 11 := #v[0, 18, 49, 32, 21, 3, 42, 7, 48, 50, 0]

private theorem bfs833 : bfsCheck 11 (adjData adj833) (witnessData witness833) = true := Eq.refl true

private theorem scores833 : scoresCheck 11 2 (witnessData witness833) scaled833.toList = true := Eq.refl true

private theorem margin833 : marginCheck 11 (adjData adj833) scaled833.toList = true := Eq.refl true

private def vertices833 : Vector code833.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code833.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code833.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code833.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code833.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code833.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code833.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code833.extra 4))⟩]

private def edges833 : List (code833.Vertex × code833.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code833.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code833.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code833.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code833.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code833.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code833.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code833.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code833.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code833.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code833.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code833.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code833.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code833.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code833.extra 4))⟩, Sum.inl 3)]

private theorem increasing833 : MostafaCompact.increasing (vertices833.toList.map (vertexKey code833)) = true := Eq.refl true

private theorem verticesChecked833 : (letI := codeOrder code833; vertexVector code833.Vertex) = vertices833 :=
  vertexVector_of_increasing code833 vertices833 increasing833

private theorem edgesChecked833 : ((orderedEdges code833) == edges833) = true := Eq.refl true

private theorem adjRaw833 : ((predecessorsFrom code833 vertices833 edges833).toList == adj833.toList) = true := Eq.refl true

private theorem adjChecked833 : (letI := codeOrder code833; indexedPredecessors code833.graph) = adj833 := by
  rw [← predecessorsFrom_eq, verticesChecked833, beq_iff_eq.mp edgesChecked833]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw833)

private theorem serial833 : serialCode code833 = [21, 288, 305, 560, 561] := Eq.refl [21, 288, 305, 560, 561]

private theorem decoded833 : decodeKey 4 [21, 288, 305, 560, 561] = some code833 := by
  rw [← serial833]
  exact decodeKey_serial code833 (by decide) (by decide +kernel)

private def code834 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[6, 0, 0, 0, 1].get⟩

private def adj834 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [4, 5, 10], [1, 6], [2, 5, 9], [2, 4, 9], [3, 7], [6, 8], [7, 10], [4, 5], [2, 8]]

private def witness834 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (7, 1), (2, 1), (8, 1), (8, 1), (3, 1), (4, 1), (5, 1), (9, 2), (6, 1)], #v[(1, 1), (0, 1), (6, 1), (1, 1), (7, 1), (7, 1), (2, 1), (3, 1), (4, 1), (8, 2), (5, 1)], #v[(7, 1), (6, 1), (0, 1), (5, 1), (1, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (5, 1), (0, 1), (6, 1), (6, 1), (1, 1), (2, 1), (3, 1), (7, 2), (4, 1)], #v[(8, 1), (7, 1), (1, 1), (6, 1), (0, 1), (1, 1), (5, 1), (4, 1), (3, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (1, 1), (6, 1), (1, 1), (0, 1), (5, 1), (4, 1), (3, 1), (1, 1), (2, 1)], #v[(3, 1), (2, 1), (4, 1), (1, 1), (5, 1), (5, 1), (0, 1), (1, 1), (2, 1), (6, 2), (3, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (5, 2), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 2), (1, 1)], #v[(9, 2), (8, 2), (2, 2), (7, 2), (1, 1), (1, 1), (6, 2), (5, 2), (4, 2), (0, 1), (3, 2)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (3, 2), (0, 1)]]

private def scaled834 : Vector Nat 11 := #v[0, 18, 42, 32, 8, 8, 42, 48, 50, 0, 48]

private theorem bfs834 : bfsCheck 11 (adjData adj834) (witnessData witness834) = true := Eq.refl true

private theorem scores834 : scoresCheck 11 2 (witnessData witness834) scaled834.toList = true := Eq.refl true

private theorem margin834 : marginCheck 11 (adjData adj834) scaled834.toList = true := Eq.refl true

private def vertices834 : Vector code834.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code834.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code834.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code834.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code834.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code834.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code834.extra 4))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code834.extra 0))⟩]

private def edges834 : List (code834.Vertex × code834.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code834.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code834.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code834.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code834.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code834.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code834.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code834.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code834.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code834.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code834.extra 0))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code834.extra 0))⟩), (Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code834.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code834.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code834.extra 4))⟩, Sum.inl 3)]

private theorem increasing834 : MostafaCompact.increasing (vertices834.toList.map (vertexKey code834)) = true := Eq.refl true

private theorem verticesChecked834 : (letI := codeOrder code834; vertexVector code834.Vertex) = vertices834 :=
  vertexVector_of_increasing code834 vertices834 increasing834

private theorem edgesChecked834 : ((orderedEdges code834) == edges834) = true := Eq.refl true

private theorem adjRaw834 : ((predecessorsFrom code834 vertices834 edges834).toList == adj834.toList) = true := Eq.refl true

private theorem adjChecked834 : (letI := codeOrder code834; indexedPredecessors code834.graph) = adj834 := by
  rw [← predecessorsFrom_eq, verticesChecked834, beq_iff_eq.mp edgesChecked834]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw834)

private theorem serial834 : serialCode code834 = [22, 288, 304, 560, 561] := Eq.refl [22, 288, 304, 560, 561]

private theorem decoded834 : decodeKey 4 [22, 288, 304, 560, 561] = some code834 := by
  rw [← serial834]
  exact decodeKey_serial code834 (by decide) (by decide +kernel)

private def code835 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 0, 0, 8].get⟩

private def adj835 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 3], [1, 3, 4], [1, 2, 11], [2, 5], [4, 6], [5, 7], [6, 8], [7, 9], [8, 10], [9, 11], [3, 10]]

private def witness835 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2)], #v[(6, 1), (5, 1), (4, 1), (5, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(6, 1), (5, 1), (5, 2), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (4, 1), (3, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled835 : Vector Nat 12 := #v[0, 20, 32, 32, 28, 24, 20, 16, 16, 20, 24, 28]

private theorem bfs835 : bfsCheck 12 (adjData adj835) (witnessData witness835) = true := Eq.refl true

private theorem scores835 : scoresCheck 12 2 (witnessData witness835) scaled835.toList = true := Eq.refl true

private theorem margin835 : marginCheck 12 (adjData adj835) scaled835.toList = true := Eq.refl true

private def vertices835 : Vector code835.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code835.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code835.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code835.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code835.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code835.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code835.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code835.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code835.extra 4))⟩]

private def edges835 : List (code835.Vertex × code835.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code835.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code835.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code835.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code835.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code835.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code835.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code835.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code835.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code835.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code835.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code835.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code835.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code835.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code835.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code835.extra 4))⟩), (Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code835.extra 4))⟩, Sum.inl 3)]

private theorem increasing835 : MostafaCompact.increasing (vertices835.toList.map (vertexKey code835)) = true := Eq.refl true

private theorem verticesChecked835 : (letI := codeOrder code835; vertexVector code835.Vertex) = vertices835 :=
  vertexVector_of_increasing code835 vertices835 increasing835

private theorem edgesChecked835 : ((orderedEdges code835) == edges835) = true := Eq.refl true

private theorem adjRaw835 : ((predecessorsFrom code835 vertices835 edges835).toList == adj835.toList) = true := Eq.refl true

private theorem adjChecked835 : (letI := codeOrder code835; indexedPredecessors code835.graph) = adj835 := by
  rw [← predecessorsFrom_eq, verticesChecked835, beq_iff_eq.mp edgesChecked835]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw835)

private theorem serial835 : serialCode code835 = [16, 288, 304, 560, 568] := Eq.refl [16, 288, 304, 560, 568]

private theorem decoded835 : decodeKey 4 [16, 288, 304, 560, 568] = some code835 := by
  rw [← serial835]
  exact decodeKey_serial code835 (by decide) (by decide +kernel)

private def code836 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 0, 1, 7].get⟩

private def adj836 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 3], [1, 4, 5], [1, 4, 11], [2, 3], [2, 6], [5, 7], [6, 8], [7, 9], [8, 10], [9, 11], [3, 10]]

private def witness836 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (2, 1), (3, 2), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (1, 1), (2, 2), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 2), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 3), (4, 2), (3, 2)], #v[(2, 1), (1, 1), (2, 2), (0, 1), (1, 1), (3, 2), (4, 2), (5, 3), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 2), (2, 2), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 3), (4, 2)], #v[(4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 3)], #v[(5, 1), (4, 1), (3, 1), (5, 3), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(6, 2), (5, 2), (4, 1), (4, 1), (5, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (5, 3), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 2), (2, 1), (3, 1), (5, 3), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 2), (1, 1), (2, 1), (4, 2), (5, 3), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled836 : Vector Nat 12 := #v[0, 86, 99, 99, 26, 79, 65, 51, 44, 51, 65, 79]

private theorem bfs836 : bfsCheck 12 (adjData adj836) (witnessData witness836) = true := Eq.refl true

private theorem scores836 : scoresCheck 12 6 (witnessData witness836) scaled836.toList = true := Eq.refl true

private theorem margin836 : marginCheck 12 (adjData adj836) scaled836.toList = true := Eq.refl true

private def vertices836 : Vector code836.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code836.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code836.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code836.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code836.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code836.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code836.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code836.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code836.extra 4))⟩]

private def edges836 : List (code836.Vertex × code836.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code836.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code836.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code836.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code836.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code836.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code836.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code836.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code836.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code836.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code836.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code836.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code836.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code836.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code836.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code836.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code836.extra 4))⟩, Sum.inl 3)]

private theorem increasing836 : MostafaCompact.increasing (vertices836.toList.map (vertexKey code836)) = true := Eq.refl true

private theorem verticesChecked836 : (letI := codeOrder code836; vertexVector code836.Vertex) = vertices836 :=
  vertexVector_of_increasing code836 vertices836 increasing836

private theorem edgesChecked836 : ((orderedEdges code836) == edges836) = true := Eq.refl true

private theorem adjRaw836 : ((predecessorsFrom code836 vertices836 edges836).toList == adj836.toList) = true := Eq.refl true

private theorem adjChecked836 : (letI := codeOrder code836; indexedPredecessors code836.graph) = adj836 := by
  rw [← predecessorsFrom_eq, verticesChecked836, beq_iff_eq.mp edgesChecked836]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw836)

private theorem serial836 : serialCode code836 = [16, 288, 304, 561, 567] := Eq.refl [16, 288, 304, 561, 567]

private theorem decoded836 : decodeKey 4 [16, 288, 304, 561, 567] = some code836 := by
  rw [← serial836]
  exact decodeKey_serial code836 (by decide) (by decide +kernel)

private def code837 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 0, 2, 6].get⟩

private def adj837 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 3], [1, 4, 6], [1, 5, 11], [2, 5], [3, 4], [2, 7], [6, 8], [7, 9], [8, 10], [9, 11], [3, 10]]

private def witness837 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (4, 1), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (4, 1), (3, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (4, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled837 : Vector Nat 12 := #v[0, 32, 34, 34, 7, 7, 24, 18, 13, 13, 18, 24]

private theorem bfs837 : bfsCheck 12 (adjData adj837) (witnessData witness837) = true := Eq.refl true

private theorem scores837 : scoresCheck 12 2 (witnessData witness837) scaled837.toList = true := Eq.refl true

private theorem margin837 : marginCheck 12 (adjData adj837) scaled837.toList = true := Eq.refl true

private def vertices837 : Vector code837.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code837.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code837.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code837.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code837.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code837.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code837.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code837.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code837.extra 4))⟩]

private def edges837 : List (code837.Vertex × code837.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code837.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code837.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code837.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code837.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code837.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code837.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code837.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code837.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code837.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code837.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code837.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code837.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code837.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code837.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code837.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code837.extra 4))⟩, Sum.inl 3)]

private theorem increasing837 : MostafaCompact.increasing (vertices837.toList.map (vertexKey code837)) = true := Eq.refl true

private theorem verticesChecked837 : (letI := codeOrder code837; vertexVector code837.Vertex) = vertices837 :=
  vertexVector_of_increasing code837 vertices837 increasing837

private theorem edgesChecked837 : ((orderedEdges code837) == edges837) = true := Eq.refl true

private theorem adjRaw837 : ((predecessorsFrom code837 vertices837 edges837).toList == adj837.toList) = true := Eq.refl true

private theorem adjChecked837 : (letI := codeOrder code837; indexedPredecessors code837.graph) = adj837 := by
  rw [← predecessorsFrom_eq, verticesChecked837, beq_iff_eq.mp edgesChecked837]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw837)

private theorem serial837 : serialCode code837 = [16, 288, 304, 562, 566] := Eq.refl [16, 288, 304, 562, 566]

private theorem decoded837 : decodeKey 4 [16, 288, 304, 562, 566] = some code837 := by
  rw [← serial837]
  exact decodeKey_serial code837 (by decide) (by decide +kernel)

private def code838 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 0, 3, 5].get⟩

private def adj838 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 3], [1, 4, 7], [1, 6, 11], [2, 5], [4, 6], [3, 5], [2, 8], [7, 9], [8, 10], [9, 11], [3, 10]]

private def witness838 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 2), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 2), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 3), (4, 2)], #v[(4, 2), (3, 2), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 2), (1, 1), (2, 1), (1, 1), (0, 1), (4, 2), (5, 3), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (4, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (4, 1), (5, 3), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 2), (4, 2), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 2), (2, 1), (5, 3), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 2), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled838 : Vector Nat 12 := #v[0, 103, 113, 113, 35, 22, 35, 63, 41, 31, 41, 63]

private theorem bfs838 : bfsCheck 12 (adjData adj838) (witnessData witness838) = true := Eq.refl true

private theorem scores838 : scoresCheck 12 6 (witnessData witness838) scaled838.toList = true := Eq.refl true

private theorem margin838 : marginCheck 12 (adjData adj838) scaled838.toList = true := Eq.refl true

private def vertices838 : Vector code838.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code838.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code838.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code838.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code838.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code838.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code838.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code838.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code838.extra 4))⟩]

private def edges838 : List (code838.Vertex × code838.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code838.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code838.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code838.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code838.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code838.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code838.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code838.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code838.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code838.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code838.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code838.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code838.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code838.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code838.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code838.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code838.extra 4))⟩, Sum.inl 3)]

private theorem increasing838 : MostafaCompact.increasing (vertices838.toList.map (vertexKey code838)) = true := Eq.refl true

private theorem verticesChecked838 : (letI := codeOrder code838; vertexVector code838.Vertex) = vertices838 :=
  vertexVector_of_increasing code838 vertices838 increasing838

private theorem edgesChecked838 : ((orderedEdges code838) == edges838) = true := Eq.refl true

private theorem adjRaw838 : ((predecessorsFrom code838 vertices838 edges838).toList == adj838.toList) = true := Eq.refl true

private theorem adjChecked838 : (letI := codeOrder code838; indexedPredecessors code838.graph) = adj838 := by
  rw [← predecessorsFrom_eq, verticesChecked838, beq_iff_eq.mp edgesChecked838]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw838)

private theorem serial838 : serialCode code838 = [16, 288, 304, 563, 565] := Eq.refl [16, 288, 304, 563, 565]

private theorem decoded838 : decodeKey 4 [16, 288, 304, 563, 565] = some code838 := by
  rw [← serial838]
  exact decodeKey_serial code838 (by decide) (by decide +kernel)

private def code839 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 0, 4, 4].get⟩

private def adj839 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 3], [1, 4, 8], [1, 7, 11], [2, 5], [4, 6], [5, 7], [3, 6], [2, 9], [8, 10], [9, 11], [3, 10]]

private def witness839 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled839 : Vector Nat 12 := #v[0, 34, 38, 38, 16, 9, 9, 16, 16, 9, 9, 16]

private theorem bfs839 : bfsCheck 12 (adjData adj839) (witnessData witness839) = true := Eq.refl true

private theorem scores839 : scoresCheck 12 2 (witnessData witness839) scaled839.toList = true := Eq.refl true

private theorem margin839 : marginCheck 12 (adjData adj839) scaled839.toList = true := Eq.refl true

private def vertices839 : Vector code839.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code839.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code839.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code839.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code839.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code839.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code839.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code839.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code839.extra 4))⟩]

private def edges839 : List (code839.Vertex × code839.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code839.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code839.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code839.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code839.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code839.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code839.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code839.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code839.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code839.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code839.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code839.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code839.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code839.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code839.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code839.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code839.extra 4))⟩, Sum.inl 3)]

private theorem increasing839 : MostafaCompact.increasing (vertices839.toList.map (vertexKey code839)) = true := Eq.refl true

private theorem verticesChecked839 : (letI := codeOrder code839; vertexVector code839.Vertex) = vertices839 :=
  vertexVector_of_increasing code839 vertices839 increasing839

private theorem edgesChecked839 : ((orderedEdges code839) == edges839) = true := Eq.refl true

private theorem adjRaw839 : ((predecessorsFrom code839 vertices839 edges839).toList == adj839.toList) = true := Eq.refl true

private theorem adjChecked839 : (letI := codeOrder code839; indexedPredecessors code839.graph) = adj839 := by
  rw [← predecessorsFrom_eq, verticesChecked839, beq_iff_eq.mp edgesChecked839]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw839)

private theorem serial839 : serialCode code839 = [16, 288, 304, 564, 564] := Eq.refl [16, 288, 304, 564, 564]

private theorem decoded839 : decodeKey 4 [16, 288, 304, 564, 564] = some code839 := by
  rw [← serial839]
  exact decodeKey_serial code839 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 828).take 12 = [[20, 288, 305, 561, 561], [20, 288, 306, 560, 561], [20, 289, 305, 560, 561], [21, 288, 304, 560, 562], [21, 288, 304, 561, 561], [21, 288, 305, 560, 561], [22, 288, 304, 560, 561], [16, 288, 304, 560, 568], [16, 288, 304, 561, 567], [16, 288, 304, 562, 566], [16, 288, 304, 563, 565], [16, 288, 304, 564, 564]] :=
  Eq.refl [[20, 288, 305, 561, 561], [20, 288, 306, 560, 561], [20, 289, 305, 560, 561], [21, 288, 304, 560, 562], [21, 288, 304, 561, 561], [21, 288, 305, 560, 561], [22, 288, 304, 560, 561], [16, 288, 304, 560, 568], [16, 288, 304, 561, 567], [16, 288, 304, 562, 566], [16, 288, 304, 563, 565], [16, 288, 304, 564, 564]]

theorem slice828 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 828 12 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded828 (MostafaFinal.strict_of_compact code828 adj828 witness828
    scaled828 2 adjChecked828.symm bfs828 scores828 margin828)
  (scoresOn_cons decoded829 (MostafaFinal.strict_of_compact code829 adj829 witness829
    scaled829 2 adjChecked829.symm bfs829 scores829 margin829)
  (scoresOn_cons decoded830 (MostafaFinal.strict_of_compact code830 adj830 witness830
    scaled830 2 adjChecked830.symm bfs830 scores830 margin830)
  (scoresOn_cons decoded831 (MostafaFinal.strict_of_compact code831 adj831 witness831
    scaled831 2 adjChecked831.symm bfs831 scores831 margin831)
  (scoresOn_cons decoded832 (MostafaFinal.strict_of_compact code832 adj832 witness832
    scaled832 6 adjChecked832.symm bfs832 scores832 margin832)
  (scoresOn_cons decoded833 (MostafaFinal.strict_of_compact code833 adj833 witness833
    scaled833 2 adjChecked833.symm bfs833 scores833 margin833)
  (scoresOn_cons decoded834 (MostafaFinal.strict_of_compact code834 adj834 witness834
    scaled834 2 adjChecked834.symm bfs834 scores834 margin834)
  (scoresOn_cons decoded835 (MostafaFinal.strict_of_compact code835 adj835 witness835
    scaled835 2 adjChecked835.symm bfs835 scores835 margin835)
  (scoresOn_cons decoded836 (MostafaFinal.strict_of_compact code836 adj836 witness836
    scaled836 6 adjChecked836.symm bfs836 scores836 margin836)
  (scoresOn_cons decoded837 (MostafaFinal.strict_of_compact code837 adj837 witness837
    scaled837 2 adjChecked837.symm bfs837 scores837 margin837)
  (scoresOn_cons decoded838 (MostafaFinal.strict_of_compact code838 adj838 witness838
    scaled838 6 adjChecked838.symm bfs838 scores838 margin838)
  (scoresOn_cons decoded839 (MostafaFinal.strict_of_compact code839 adj839 witness839
    scaled839 2 adjChecked839.symm bfs839 scores839 margin839)
  (scoresOn_nil 4)))))))))))))

end Orbit4At828N12
