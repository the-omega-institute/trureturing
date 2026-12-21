/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From0600/Orbit4At696N12Extra
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 696 through 707. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At696N12Extra

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code696 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 2, 3, 0, 1].get⟩

private def adj696 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3, 6], [4, 5, 9], [1, 5], [2, 8, 9], [2, 3], [1, 7], [6, 8], [4, 7], [2, 4]]

private def witness696 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 2), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 2), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 2), (4, 2), (1, 1), (3, 1), (0, 1), (2, 1), (3, 1), (2, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (4, 2), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (4, 2), (1, 1), (0, 1), (1, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 2), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (4, 1), (3, 1), (2, 1), (0, 1)]]

private def scaled696 : Vector Nat 10 := #v[0, 25, 18, 18, 15, 18, 14, 14, 14, 0]

private theorem bfs696 : bfsCheck 10 (adjData adj696) (witnessData witness696) = true := Eq.refl true

private theorem scores696 : scoresCheck 10 2 (witnessData witness696) scaled696.toList = true := Eq.refl true

private theorem margin696 : marginCheck 10 (adjData adj696) scaled696.toList = true := Eq.refl true

private def vertices696 : Vector code696.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code696.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code696.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code696.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code696.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code696.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code696.extra 4))⟩]

private def edges696 : List (code696.Vertex × code696.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code696.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code696.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code696.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code696.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code696.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code696.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code696.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code696.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code696.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code696.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code696.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code696.extra 4))⟩, Sum.inl 3)]

private theorem increasing696 : MostafaCompact.increasing (vertices696.toList.map (vertexKey code696)) = true := Eq.refl true

private theorem verticesChecked696 : (letI := codeOrder code696; vertexVector code696.Vertex) = vertices696 :=
  vertexVector_of_increasing code696 vertices696 increasing696

private theorem edgesChecked696 : ((orderedEdges code696) == edges696) = true := Eq.refl true

private theorem adjRaw696 : ((predecessorsFrom code696 vertices696 edges696).toList == adj696.toList) = true := Eq.refl true

private theorem adjChecked696 : (letI := codeOrder code696; indexedPredecessors code696.graph) = adj696 := by
  rw [← predecessorsFrom_eq, verticesChecked696, beq_iff_eq.mp edgesChecked696]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw696)

private theorem serial696 : serialCode code696 = [16, 290, 307, 560, 561] := Eq.refl [16, 290, 307, 560, 561]

private theorem decoded696 : decodeKey 4 [16, 290, 307, 560, 561] = some code696 := by
  rw [← serial696]
  exact decodeKey_serial code696 (by decide) (by decide +kernel)

private def code697 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 0, 0, 5].get⟩

private def adj697 : Vector (List (Fin 10)) 10 := #v[[1], [0, 2], [1, 3, 4], [2, 4, 5], [2, 3, 9], [3, 6], [5, 7], [6, 8], [7, 9], [4, 8]]

private def witness697 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 2), (5, 2), (4, 2), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled697 : Vector Nat 10 := #v[0, 16, 28, 21, 21, 15, 9, 6, 9, 15]

private theorem bfs697 : bfsCheck 10 (adjData adj697) (witnessData witness697) = true := Eq.refl true

private theorem scores697 : scoresCheck 10 2 (witnessData witness697) scaled697.toList = true := Eq.refl true

private theorem margin697 : marginCheck 10 (adjData adj697) scaled697.toList = true := Eq.refl true

private def vertices697 : Vector code697.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code697.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code697.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code697.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code697.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code697.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code697.extra 4))⟩]

private def edges697 : List (code697.Vertex × code697.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code697.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code697.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code697.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code697.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code697.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code697.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code697.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code697.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code697.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code697.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code697.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code697.extra 4))⟩, Sum.inl 3)]

private theorem increasing697 : MostafaCompact.increasing (vertices697.toList.map (vertexKey code697)) = true := Eq.refl true

private theorem verticesChecked697 : (letI := codeOrder code697; vertexVector code697.Vertex) = vertices697 :=
  vertexVector_of_increasing code697 vertices697 increasing697

private theorem edgesChecked697 : ((orderedEdges code697) == edges697) = true := Eq.refl true

private theorem adjRaw697 : ((predecessorsFrom code697 vertices697 edges697).toList == adj697.toList) = true := Eq.refl true

private theorem adjChecked697 : (letI := codeOrder code697; indexedPredecessors code697.graph) = adj697 := by
  rw [← predecessorsFrom_eq, verticesChecked697, beq_iff_eq.mp edgesChecked697]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw697)

private theorem serial697 : serialCode code697 = [17, 288, 304, 560, 565] := Eq.refl [17, 288, 304, 560, 565]

private theorem decoded697 : decodeKey 4 [17, 288, 304, 560, 565] = some code697 := by
  rw [← serial697]
  exact decodeKey_serial code697 (by decide) (by decide +kernel)

private def code698 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 0, 1, 4].get⟩

private def adj698 : Vector (List (Fin 10)) 10 := #v[[1], [0, 2], [1, 3, 4], [2, 5, 6], [2, 5, 9], [3, 4], [3, 7], [6, 8], [7, 9], [4, 8]]

private def witness698 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 2), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 2), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 2), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 2), (1, 1), (1, 1), (2, 1), (3, 1), (3, 2)], #v[(3, 1), (2, 1), (1, 1), (2, 2), (0, 1), (1, 1), (3, 2), (3, 1), (2, 1), (1, 1)], #v[(4, 2), (3, 2), (2, 2), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 2), (1, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled698 : Vector Nat 10 := #v[0, 16, 31, 21, 21, 3, 12, 6, 6, 12]

private theorem bfs698 : bfsCheck 10 (adjData adj698) (witnessData witness698) = true := Eq.refl true

private theorem scores698 : scoresCheck 10 2 (witnessData witness698) scaled698.toList = true := Eq.refl true

private theorem margin698 : marginCheck 10 (adjData adj698) scaled698.toList = true := Eq.refl true

private def vertices698 : Vector code698.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code698.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code698.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code698.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code698.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code698.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code698.extra 4))⟩]

private def edges698 : List (code698.Vertex × code698.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code698.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code698.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code698.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code698.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code698.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code698.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code698.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code698.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code698.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code698.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code698.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code698.extra 4))⟩, Sum.inl 3)]

private theorem increasing698 : MostafaCompact.increasing (vertices698.toList.map (vertexKey code698)) = true := Eq.refl true

private theorem verticesChecked698 : (letI := codeOrder code698; vertexVector code698.Vertex) = vertices698 :=
  vertexVector_of_increasing code698 vertices698 increasing698

private theorem edgesChecked698 : ((orderedEdges code698) == edges698) = true := Eq.refl true

private theorem adjRaw698 : ((predecessorsFrom code698 vertices698 edges698).toList == adj698.toList) = true := Eq.refl true

private theorem adjChecked698 : (letI := codeOrder code698; indexedPredecessors code698.graph) = adj698 := by
  rw [← predecessorsFrom_eq, verticesChecked698, beq_iff_eq.mp edgesChecked698]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw698)

private theorem serial698 : serialCode code698 = [17, 288, 304, 561, 564] := Eq.refl [17, 288, 304, 561, 564]

private theorem decoded698 : decodeKey 4 [17, 288, 304, 561, 564] = some code698 := by
  rw [← serial698]
  exact decodeKey_serial code698 (by decide) (by decide +kernel)

private def code699 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 0, 2, 3].get⟩

private def adj699 : Vector (List (Fin 10)) 10 := #v[[1], [0, 2], [1, 3, 4], [2, 5, 7], [2, 6, 9], [3, 6], [4, 5], [3, 8], [7, 9], [4, 8]]

private def witness699 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 2), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 2), (4, 2), (3, 2), (2, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 2), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled699 : Vector Nat 10 := #v[0, 16, 32, 22, 22, 4, 4, 8, 4, 8]

private theorem bfs699 : bfsCheck 10 (adjData adj699) (witnessData witness699) = true := Eq.refl true

private theorem scores699 : scoresCheck 10 2 (witnessData witness699) scaled699.toList = true := Eq.refl true

private theorem margin699 : marginCheck 10 (adjData adj699) scaled699.toList = true := Eq.refl true

private def vertices699 : Vector code699.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code699.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code699.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code699.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code699.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code699.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code699.extra 4))⟩]

private def edges699 : List (code699.Vertex × code699.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code699.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code699.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code699.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code699.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code699.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code699.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code699.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code699.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code699.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code699.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code699.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code699.extra 4))⟩, Sum.inl 3)]

private theorem increasing699 : MostafaCompact.increasing (vertices699.toList.map (vertexKey code699)) = true := Eq.refl true

private theorem verticesChecked699 : (letI := codeOrder code699; vertexVector code699.Vertex) = vertices699 :=
  vertexVector_of_increasing code699 vertices699 increasing699

private theorem edgesChecked699 : ((orderedEdges code699) == edges699) = true := Eq.refl true

private theorem adjRaw699 : ((predecessorsFrom code699 vertices699 edges699).toList == adj699.toList) = true := Eq.refl true

private theorem adjChecked699 : (letI := codeOrder code699; indexedPredecessors code699.graph) = adj699 := by
  rw [← predecessorsFrom_eq, verticesChecked699, beq_iff_eq.mp edgesChecked699]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw699)

private theorem serial699 : serialCode code699 = [17, 288, 304, 562, 563] := Eq.refl [17, 288, 304, 562, 563]

private theorem decoded699 : decodeKey 4 [17, 288, 304, 562, 563] = some code699 := by
  rw [← serial699]
  exact decodeKey_serial code699 (by decide) (by decide +kernel)

private def code700 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 1, 0, 4].get⟩

private def adj700 : Vector (List (Fin 10)) 10 := #v[[1], [0, 2], [1, 3, 5], [2, 4, 6], [3, 5, 9], [2, 4], [3, 7], [6, 8], [7, 9], [4, 8]]

private def witness700 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (6, 3), (5, 2)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 3), (4, 2)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (4, 3), (3, 2)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 2), (3, 2), (2, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 2), (1, 1), (0, 1), (3, 2), (4, 3), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 2), (4, 3), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 3), (5, 3), (4, 3), (3, 2), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 2), (4, 2), (3, 2), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled700 : Vector Nat 10 := #v[0, 48, 92, 88, 64, 24, 40, 18, 14, 32]

private theorem bfs700 : bfsCheck 10 (adjData adj700) (witnessData witness700) = true := Eq.refl true

private theorem scores700 : scoresCheck 10 6 (witnessData witness700) scaled700.toList = true := Eq.refl true

private theorem margin700 : marginCheck 10 (adjData adj700) scaled700.toList = true := Eq.refl true

private def vertices700 : Vector code700.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code700.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code700.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code700.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code700.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code700.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code700.extra 4))⟩]

private def edges700 : List (code700.Vertex × code700.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code700.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code700.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code700.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code700.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code700.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code700.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code700.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code700.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code700.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code700.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code700.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code700.extra 4))⟩, Sum.inl 3)]

private theorem increasing700 : MostafaCompact.increasing (vertices700.toList.map (vertexKey code700)) = true := Eq.refl true

private theorem verticesChecked700 : (letI := codeOrder code700; vertexVector code700.Vertex) = vertices700 :=
  vertexVector_of_increasing code700 vertices700 increasing700

private theorem edgesChecked700 : ((orderedEdges code700) == edges700) = true := Eq.refl true

private theorem adjRaw700 : ((predecessorsFrom code700 vertices700 edges700).toList == adj700.toList) = true := Eq.refl true

private theorem adjChecked700 : (letI := codeOrder code700; indexedPredecessors code700.graph) = adj700 := by
  rw [← predecessorsFrom_eq, verticesChecked700, beq_iff_eq.mp edgesChecked700]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw700)

private theorem serial700 : serialCode code700 = [17, 288, 305, 560, 564] := Eq.refl [17, 288, 305, 560, 564]

private theorem decoded700 : decodeKey 4 [17, 288, 305, 560, 564] = some code700 := by
  rw [← serial700]
  exact decodeKey_serial code700 (by decide) (by decide +kernel)

private def code701 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 1, 1, 3].get⟩

private def adj701 : Vector (List (Fin 10)) 10 := #v[[1], [0, 2], [1, 3, 5], [2, 6, 7], [5, 6, 9], [2, 4], [3, 4], [3, 8], [7, 9], [4, 8]]

private def witness701 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (4, 1), (5, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 2), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 2), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled701 : Vector Nat 10 := #v[0, 16, 32, 24, 16, 12, 4, 10, 4, 6]

private theorem bfs701 : bfsCheck 10 (adjData adj701) (witnessData witness701) = true := Eq.refl true

private theorem scores701 : scoresCheck 10 2 (witnessData witness701) scaled701.toList = true := Eq.refl true

private theorem margin701 : marginCheck 10 (adjData adj701) scaled701.toList = true := Eq.refl true

private def vertices701 : Vector code701.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code701.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code701.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code701.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code701.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code701.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code701.extra 4))⟩]

private def edges701 : List (code701.Vertex × code701.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code701.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code701.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code701.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code701.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code701.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code701.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code701.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code701.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code701.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code701.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code701.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code701.extra 4))⟩, Sum.inl 3)]

private theorem increasing701 : MostafaCompact.increasing (vertices701.toList.map (vertexKey code701)) = true := Eq.refl true

private theorem verticesChecked701 : (letI := codeOrder code701; vertexVector code701.Vertex) = vertices701 :=
  vertexVector_of_increasing code701 vertices701 increasing701

private theorem edgesChecked701 : ((orderedEdges code701) == edges701) = true := Eq.refl true

private theorem adjRaw701 : ((predecessorsFrom code701 vertices701 edges701).toList == adj701.toList) = true := Eq.refl true

private theorem adjChecked701 : (letI := codeOrder code701; indexedPredecessors code701.graph) = adj701 := by
  rw [← predecessorsFrom_eq, verticesChecked701, beq_iff_eq.mp edgesChecked701]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw701)

private theorem serial701 : serialCode code701 = [17, 288, 305, 561, 563] := Eq.refl [17, 288, 305, 561, 563]

private theorem decoded701 : decodeKey 4 [17, 288, 305, 561, 563] = some code701 := by
  rw [← serial701]
  exact decodeKey_serial code701 (by decide) (by decide +kernel)

private def code702 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 1, 2, 2].get⟩

private def adj702 : Vector (List (Fin 10)) 10 := #v[[1], [0, 2], [1, 3, 5], [2, 6, 8], [5, 7, 9], [2, 4], [3, 7], [4, 6], [3, 9], [4, 8]]

private def witness702 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 2)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 2)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 2)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 3), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 3), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(5, 2), (4, 2), (3, 2), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(5, 2), (4, 2), (3, 2), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled702 : Vector Nat 10 := #v[0, 48, 98, 72, 48, 38, 20, 14, 20, 14]

private theorem bfs702 : bfsCheck 10 (adjData adj702) (witnessData witness702) = true := Eq.refl true

private theorem scores702 : scoresCheck 10 6 (witnessData witness702) scaled702.toList = true := Eq.refl true

private theorem margin702 : marginCheck 10 (adjData adj702) scaled702.toList = true := Eq.refl true

private def vertices702 : Vector code702.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code702.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code702.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code702.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code702.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code702.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code702.extra 4))⟩]

private def edges702 : List (code702.Vertex × code702.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code702.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code702.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code702.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code702.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code702.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code702.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code702.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code702.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code702.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code702.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code702.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code702.extra 4))⟩, Sum.inl 3)]

private theorem increasing702 : MostafaCompact.increasing (vertices702.toList.map (vertexKey code702)) = true := Eq.refl true

private theorem verticesChecked702 : (letI := codeOrder code702; vertexVector code702.Vertex) = vertices702 :=
  vertexVector_of_increasing code702 vertices702 increasing702

private theorem edgesChecked702 : ((orderedEdges code702) == edges702) = true := Eq.refl true

private theorem adjRaw702 : ((predecessorsFrom code702 vertices702 edges702).toList == adj702.toList) = true := Eq.refl true

private theorem adjChecked702 : (letI := codeOrder code702; indexedPredecessors code702.graph) = adj702 := by
  rw [← predecessorsFrom_eq, verticesChecked702, beq_iff_eq.mp edgesChecked702]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw702)

private theorem serial702 : serialCode code702 = [17, 288, 305, 562, 562] := Eq.refl [17, 288, 305, 562, 562]

private theorem decoded702 : decodeKey 4 [17, 288, 305, 562, 562] = some code702 := by
  rw [← serial702]
  exact decodeKey_serial code702 (by decide) (by decide +kernel)

private def code703 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 2, 0, 3].get⟩

private def adj703 : Vector (List (Fin 10)) 10 := #v[[1], [0, 2], [1, 3, 5], [2, 4, 7], [3, 6, 9], [2, 6], [4, 5], [3, 8], [7, 9], [4, 8]]

private def witness703 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (4, 1), (5, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled703 : Vector Nat 10 := #v[0, 16, 33, 31, 19, 6, 5, 9, 2, 5]

private theorem bfs703 : bfsCheck 10 (adjData adj703) (witnessData witness703) = true := Eq.refl true

private theorem scores703 : scoresCheck 10 2 (witnessData witness703) scaled703.toList = true := Eq.refl true

private theorem margin703 : marginCheck 10 (adjData adj703) scaled703.toList = true := Eq.refl true

private def vertices703 : Vector code703.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code703.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code703.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code703.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code703.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code703.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code703.extra 4))⟩]

private def edges703 : List (code703.Vertex × code703.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code703.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code703.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code703.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code703.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code703.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code703.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code703.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code703.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code703.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code703.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code703.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code703.extra 4))⟩, Sum.inl 3)]

private theorem increasing703 : MostafaCompact.increasing (vertices703.toList.map (vertexKey code703)) = true := Eq.refl true

private theorem verticesChecked703 : (letI := codeOrder code703; vertexVector code703.Vertex) = vertices703 :=
  vertexVector_of_increasing code703 vertices703 increasing703

private theorem edgesChecked703 : ((orderedEdges code703) == edges703) = true := Eq.refl true

private theorem adjRaw703 : ((predecessorsFrom code703 vertices703 edges703).toList == adj703.toList) = true := Eq.refl true

private theorem adjChecked703 : (letI := codeOrder code703; indexedPredecessors code703.graph) = adj703 := by
  rw [← predecessorsFrom_eq, verticesChecked703, beq_iff_eq.mp edgesChecked703]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw703)

private theorem serial703 : serialCode code703 = [17, 288, 306, 560, 563] := Eq.refl [17, 288, 306, 560, 563]

private theorem decoded703 : decodeKey 4 [17, 288, 306, 560, 563] = some code703 := by
  rw [← serial703]
  exact decodeKey_serial code703 (by decide) (by decide +kernel)

private def code704 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 2, 1, 2].get⟩

private def adj704 : Vector (List (Fin 10)) 10 := #v[[1], [0, 2], [1, 3, 5], [2, 7, 8], [6, 7, 9], [2, 6], [4, 5], [3, 4], [3, 9], [4, 8]]

private def witness704 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (5, 2), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (4, 2), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (3, 2), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (1, 1), (1, 1), (2, 1)], #v[(5, 2), (4, 2), (3, 2), (2, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 2), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 2), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled704 : Vector Nat 10 := #v[0, 16, 34, 26, 12, 10, 8, 6, 8, 4]

private theorem bfs704 : bfsCheck 10 (adjData adj704) (witnessData witness704) = true := Eq.refl true

private theorem scores704 : scoresCheck 10 2 (witnessData witness704) scaled704.toList = true := Eq.refl true

private theorem margin704 : marginCheck 10 (adjData adj704) scaled704.toList = true := Eq.refl true

private def vertices704 : Vector code704.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code704.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code704.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code704.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code704.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code704.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code704.extra 4))⟩]

private def edges704 : List (code704.Vertex × code704.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code704.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code704.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code704.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code704.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code704.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code704.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code704.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code704.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code704.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code704.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code704.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code704.extra 4))⟩, Sum.inl 3)]

private theorem increasing704 : MostafaCompact.increasing (vertices704.toList.map (vertexKey code704)) = true := Eq.refl true

private theorem verticesChecked704 : (letI := codeOrder code704; vertexVector code704.Vertex) = vertices704 :=
  vertexVector_of_increasing code704 vertices704 increasing704

private theorem edgesChecked704 : ((orderedEdges code704) == edges704) = true := Eq.refl true

private theorem adjRaw704 : ((predecessorsFrom code704 vertices704 edges704).toList == adj704.toList) = true := Eq.refl true

private theorem adjChecked704 : (letI := codeOrder code704; indexedPredecessors code704.graph) = adj704 := by
  rw [← predecessorsFrom_eq, verticesChecked704, beq_iff_eq.mp edgesChecked704]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw704)

private theorem serial704 : serialCode code704 = [17, 288, 306, 561, 562] := Eq.refl [17, 288, 306, 561, 562]

private theorem decoded704 : decodeKey 4 [17, 288, 306, 561, 562] = some code704 := by
  rw [← serial704]
  exact decodeKey_serial code704 (by decide) (by decide +kernel)

private def code705 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 3, 0, 2].get⟩

private def adj705 : Vector (List (Fin 10)) 10 := #v[[1], [0, 2], [1, 3, 5], [2, 4, 8], [3, 7, 9], [2, 6], [5, 7], [4, 6], [3, 9], [4, 8]]

private def witness705 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 2)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 2)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 2)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 2)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 3)], #v[(4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1), (4, 3), (3, 1)], #v[(5, 2), (4, 2), (3, 2), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 2), (3, 1), (4, 3), (3, 2), (0, 1), (1, 1)], #v[(5, 2), (4, 2), (3, 2), (2, 2), (1, 1), (4, 3), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled705 : Vector Nat 10 := #v[0, 48, 108, 86, 56, 32, 20, 24, 14, 8]

private theorem bfs705 : bfsCheck 10 (adjData adj705) (witnessData witness705) = true := Eq.refl true

private theorem scores705 : scoresCheck 10 6 (witnessData witness705) scaled705.toList = true := Eq.refl true

private theorem margin705 : marginCheck 10 (adjData adj705) scaled705.toList = true := Eq.refl true

private def vertices705 : Vector code705.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code705.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code705.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code705.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code705.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code705.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code705.extra 4))⟩]

private def edges705 : List (code705.Vertex × code705.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code705.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code705.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code705.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code705.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code705.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code705.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code705.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code705.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code705.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code705.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code705.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code705.extra 4))⟩, Sum.inl 3)]

private theorem increasing705 : MostafaCompact.increasing (vertices705.toList.map (vertexKey code705)) = true := Eq.refl true

private theorem verticesChecked705 : (letI := codeOrder code705; vertexVector code705.Vertex) = vertices705 :=
  vertexVector_of_increasing code705 vertices705 increasing705

private theorem edgesChecked705 : ((orderedEdges code705) == edges705) = true := Eq.refl true

private theorem adjRaw705 : ((predecessorsFrom code705 vertices705 edges705).toList == adj705.toList) = true := Eq.refl true

private theorem adjChecked705 : (letI := codeOrder code705; indexedPredecessors code705.graph) = adj705 := by
  rw [← predecessorsFrom_eq, verticesChecked705, beq_iff_eq.mp edgesChecked705]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw705)

private theorem serial705 : serialCode code705 = [17, 288, 307, 560, 562] := Eq.refl [17, 288, 307, 560, 562]

private theorem decoded705 : decodeKey 4 [17, 288, 307, 560, 562] = some code705 := by
  rw [← serial705]
  exact decodeKey_serial code705 (by decide) (by decide +kernel)

private def code706 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 3, 1, 1].get⟩

private def adj706 : Vector (List (Fin 10)) 10 := #v[[1], [0, 2], [1, 3, 5], [2, 8, 9], [7, 8, 9], [2, 6], [5, 7], [4, 6], [3, 4], [3, 4]]

private def witness706 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (5, 2), (3, 1), (4, 1), (5, 1), (4, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (4, 2), (2, 1), (3, 1), (4, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (3, 2), (1, 1), (2, 1), (3, 1), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 2), (2, 1), (3, 1), (3, 2), (1, 1), (1, 1)], #v[(5, 2), (4, 2), (3, 2), (2, 2), (0, 1), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 2), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1), (2, 2)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (2, 2), (0, 1)]]

private def scaled706 : Vector Nat 10 := #v[0, 16, 36, 23, 11, 14, 10, 8, 5, 5]

private theorem bfs706 : bfsCheck 10 (adjData adj706) (witnessData witness706) = true := Eq.refl true

private theorem scores706 : scoresCheck 10 2 (witnessData witness706) scaled706.toList = true := Eq.refl true

private theorem margin706 : marginCheck 10 (adjData adj706) scaled706.toList = true := Eq.refl true

private def vertices706 : Vector code706.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code706.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code706.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code706.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code706.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code706.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code706.extra 4))⟩]

private def edges706 : List (code706.Vertex × code706.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code706.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code706.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code706.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code706.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code706.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code706.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code706.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code706.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code706.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code706.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code706.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code706.extra 4))⟩, Sum.inl 3)]

private theorem increasing706 : MostafaCompact.increasing (vertices706.toList.map (vertexKey code706)) = true := Eq.refl true

private theorem verticesChecked706 : (letI := codeOrder code706; vertexVector code706.Vertex) = vertices706 :=
  vertexVector_of_increasing code706 vertices706 increasing706

private theorem edgesChecked706 : ((orderedEdges code706) == edges706) = true := Eq.refl true

private theorem adjRaw706 : ((predecessorsFrom code706 vertices706 edges706).toList == adj706.toList) = true := Eq.refl true

private theorem adjChecked706 : (letI := codeOrder code706; indexedPredecessors code706.graph) = adj706 := by
  rw [← predecessorsFrom_eq, verticesChecked706, beq_iff_eq.mp edgesChecked706]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw706)

private theorem serial706 : serialCode code706 = [17, 288, 307, 561, 561] := Eq.refl [17, 288, 307, 561, 561]

private theorem decoded706 : decodeKey 4 [17, 288, 307, 561, 561] = some code706 := by
  rw [← serial706]
  exact decodeKey_serial code706 (by decide) (by decide +kernel)

private def code707 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 4, 0, 1].get⟩

private def adj707 : Vector (List (Fin 10)) 10 := #v[[1], [0, 2], [1, 3, 5], [2, 4, 9], [3, 8, 9], [2, 6], [5, 7], [6, 8], [4, 7], [3, 4]]

private def witness707 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 2)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (0, 1)]]

private def scaled707 : Vector Nat 10 := #v[0, 16, 37, 23, 15, 15, 10, 7, 9, 0]

private theorem bfs707 : bfsCheck 10 (adjData adj707) (witnessData witness707) = true := Eq.refl true

private theorem scores707 : scoresCheck 10 2 (witnessData witness707) scaled707.toList = true := Eq.refl true

private theorem margin707 : marginCheck 10 (adjData adj707) scaled707.toList = true := Eq.refl true

private def vertices707 : Vector code707.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code707.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code707.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code707.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code707.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code707.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code707.extra 4))⟩]

private def edges707 : List (code707.Vertex × code707.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code707.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code707.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code707.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code707.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code707.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code707.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code707.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code707.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code707.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code707.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code707.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code707.extra 4))⟩, Sum.inl 3)]

private theorem increasing707 : MostafaCompact.increasing (vertices707.toList.map (vertexKey code707)) = true := Eq.refl true

private theorem verticesChecked707 : (letI := codeOrder code707; vertexVector code707.Vertex) = vertices707 :=
  vertexVector_of_increasing code707 vertices707 increasing707

private theorem edgesChecked707 : ((orderedEdges code707) == edges707) = true := Eq.refl true

private theorem adjRaw707 : ((predecessorsFrom code707 vertices707 edges707).toList == adj707.toList) = true := Eq.refl true

private theorem adjChecked707 : (letI := codeOrder code707; indexedPredecessors code707.graph) = adj707 := by
  rw [← predecessorsFrom_eq, verticesChecked707, beq_iff_eq.mp edgesChecked707]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw707)

private theorem serial707 : serialCode code707 = [17, 288, 308, 560, 561] := Eq.refl [17, 288, 308, 560, 561]

private theorem decoded707 : decodeKey 4 [17, 288, 308, 560, 561] = some code707 := by
  rw [← serial707]
  exact decodeKey_serial code707 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 696).take 12 = [[16, 290, 307, 560, 561], [17, 288, 304, 560, 565], [17, 288, 304, 561, 564], [17, 288, 304, 562, 563], [17, 288, 305, 560, 564], [17, 288, 305, 561, 563], [17, 288, 305, 562, 562], [17, 288, 306, 560, 563], [17, 288, 306, 561, 562], [17, 288, 307, 560, 562], [17, 288, 307, 561, 561], [17, 288, 308, 560, 561]] :=
  Eq.refl [[16, 290, 307, 560, 561], [17, 288, 304, 560, 565], [17, 288, 304, 561, 564], [17, 288, 304, 562, 563], [17, 288, 305, 560, 564], [17, 288, 305, 561, 563], [17, 288, 305, 562, 562], [17, 288, 306, 560, 563], [17, 288, 306, 561, 562], [17, 288, 307, 560, 562], [17, 288, 307, 561, 561], [17, 288, 308, 560, 561]]

theorem slice696 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 696 12 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded696 (MostafaFinal.strict_of_compact code696 adj696 witness696
    scaled696 2 adjChecked696.symm bfs696 scores696 margin696)
  (scoresOn_cons decoded697 (MostafaFinal.strict_of_compact code697 adj697 witness697
    scaled697 2 adjChecked697.symm bfs697 scores697 margin697)
  (scoresOn_cons decoded698 (MostafaFinal.strict_of_compact code698 adj698 witness698
    scaled698 2 adjChecked698.symm bfs698 scores698 margin698)
  (scoresOn_cons decoded699 (MostafaFinal.strict_of_compact code699 adj699 witness699
    scaled699 2 adjChecked699.symm bfs699 scores699 margin699)
  (scoresOn_cons decoded700 (MostafaFinal.strict_of_compact code700 adj700 witness700
    scaled700 6 adjChecked700.symm bfs700 scores700 margin700)
  (scoresOn_cons decoded701 (MostafaFinal.strict_of_compact code701 adj701 witness701
    scaled701 2 adjChecked701.symm bfs701 scores701 margin701)
  (scoresOn_cons decoded702 (MostafaFinal.strict_of_compact code702 adj702 witness702
    scaled702 6 adjChecked702.symm bfs702 scores702 margin702)
  (scoresOn_cons decoded703 (MostafaFinal.strict_of_compact code703 adj703 witness703
    scaled703 2 adjChecked703.symm bfs703 scores703 margin703)
  (scoresOn_cons decoded704 (MostafaFinal.strict_of_compact code704 adj704 witness704
    scaled704 2 adjChecked704.symm bfs704 scores704 margin704)
  (scoresOn_cons decoded705 (MostafaFinal.strict_of_compact code705 adj705 witness705
    scaled705 6 adjChecked705.symm bfs705 scores705 margin705)
  (scoresOn_cons decoded706 (MostafaFinal.strict_of_compact code706 adj706 witness706
    scaled706 2 adjChecked706.symm bfs706 scores706 margin706)
  (scoresOn_cons decoded707 (MostafaFinal.strict_of_compact code707 adj707 witness707
    scaled707 2 adjChecked707.symm bfs707 scores707 margin707)
  (scoresOn_nil 4)))))))))))))

end Orbit4At696N12Extra
