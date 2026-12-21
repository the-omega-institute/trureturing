/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From0600/Orbit4At660N12
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 660 through 671. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At660N12

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code660 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[2, 1, 1, 3, 4].get⟩

private def adj660 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 8, 10], [2, 4], [7, 11, 14], [2, 6], [4, 9], [8, 10], [4, 9], [6, 12], [11, 13], [12, 14], [6, 13]]

private def witness660 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (5, 1), (4, 1), (6, 1), (7, 2), (6, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (4, 1), (3, 1), (5, 1), (6, 2), (5, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (3, 1), (1, 1), (2, 2), (1, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (0, 1), (1, 1), (5, 1), (6, 2), (5, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (5, 1), (4, 1), (0, 1), (1, 1), (2, 2), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 2), (3, 2), (6, 2), (5, 2), (1, 1), (0, 1), (1, 1), (7, 2), (8, 2), (8, 2), (7, 2)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (5, 1), (4, 1), (2, 2), (1, 1), (0, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (5, 1), (4, 1), (1, 1), (2, 1), (6, 1), (7, 2), (6, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (6, 1), (5, 1), (2, 1), (3, 1), (7, 1), (8, 2), (7, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (6, 1), (5, 1), (2, 1), (3, 1), (7, 1), (8, 2), (7, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (5, 1), (4, 1), (1, 1), (2, 1), (6, 1), (7, 2), (6, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled660 : Vector Nat 15 := #v[0, 26, 126, 48, 67, 80, 82, 90, 12, 1, 12, 22, 2, 2, 22]

private theorem bfs660 : bfsCheck 15 (adjData adj660) (witnessData witness660) = true := Eq.refl true

private theorem scores660 : scoresCheck 15 2 (witnessData witness660) scaled660.toList = true := Eq.refl true

private theorem margin660 : marginCheck 15 (adjData adj660) scaled660.toList = true := Eq.refl true

private def vertices660 : Vector code660.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code660.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code660.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code660.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code660.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code660.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code660.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code660.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code660.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code660.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code660.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code660.extra 4))⟩]

private def edges660 : List (code660.Vertex × code660.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code660.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code660.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code660.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code660.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code660.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code660.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code660.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code660.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code660.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code660.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code660.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code660.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code660.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code660.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code660.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code660.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code660.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code660.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code660.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code660.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code660.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code660.extra 4))⟩, Sum.inl 3)]

private theorem increasing660 : MostafaCompact.increasing (vertices660.toList.map (vertexKey code660)) = true := Eq.refl true

private theorem verticesChecked660 : (letI := codeOrder code660; vertexVector code660.Vertex) = vertices660 :=
  vertexVector_of_increasing code660 vertices660 increasing660

private theorem edgesChecked660 : ((orderedEdges code660) == edges660) = true := Eq.refl true

private theorem adjRaw660 : ((predecessorsFrom code660 vertices660 edges660).toList == adj660.toList) = true := Eq.refl true

private theorem adjChecked660 : (letI := codeOrder code660; indexedPredecessors code660.graph) = adj660 := by
  rw [← predecessorsFrom_eq, verticesChecked660, beq_iff_eq.mp edgesChecked660]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw660)

private theorem serial660 : serialCode code660 = [18, 289, 305, 547, 820] := Eq.refl [18, 289, 305, 547, 820]

private theorem decoded660 : decodeKey 4 [18, 289, 305, 547, 820] = some code660 := by
  rw [← serial660]
  exact decodeKey_serial code660 (by decide) (by decide +kernel)

private def code661 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[2, 1, 2, 3, 3].get⟩

private def adj661 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 9, 11], [2, 4], [8, 12, 14], [2, 8], [6, 7], [4, 10], [9, 11], [4, 10], [6, 13], [12, 14], [6, 13]]

private def witness661 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (6, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 2), (1, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 2), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (5, 1), (4, 1), (0, 1), (2, 1), (1, 1), (6, 1), (7, 2), (6, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (1, 1), (1, 1), (0, 1), (5, 1), (6, 2), (5, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (6, 1), (4, 1), (5, 1), (0, 1), (1, 1), (2, 2), (7, 1), (8, 2), (7, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 2), (3, 2), (7, 2), (5, 2), (6, 2), (1, 1), (0, 1), (1, 1), (8, 2), (9, 4), (8, 2)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (6, 1), (4, 1), (5, 1), (2, 2), (1, 1), (0, 1), (7, 1), (8, 2), (7, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (6, 1), (5, 1), (1, 1), (3, 1), (2, 1), (7, 1), (8, 2), (7, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (7, 2), (6, 2), (2, 2), (4, 2), (3, 2), (8, 2), (9, 4), (8, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (6, 1), (5, 1), (1, 1), (3, 1), (2, 1), (7, 1), (8, 2), (7, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled661 : Vector Nat 15 := #v[0, 52, 252, 96, 134, 160, 134, 180, 160, 24, 2, 24, 24, 2, 24]

private theorem bfs661 : bfsCheck 15 (adjData adj661) (witnessData witness661) = true := Eq.refl true

private theorem scores661 : scoresCheck 15 4 (witnessData witness661) scaled661.toList = true := Eq.refl true

private theorem margin661 : marginCheck 15 (adjData adj661) scaled661.toList = true := Eq.refl true

private def vertices661 : Vector code661.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code661.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code661.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code661.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code661.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code661.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code661.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code661.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code661.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code661.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code661.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code661.extra 4))⟩]

private def edges661 : List (code661.Vertex × code661.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code661.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code661.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code661.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code661.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code661.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code661.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code661.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code661.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code661.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code661.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code661.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code661.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code661.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code661.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code661.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code661.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code661.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code661.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code661.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code661.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code661.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code661.extra 4))⟩, Sum.inl 3)]

private theorem increasing661 : MostafaCompact.increasing (vertices661.toList.map (vertexKey code661)) = true := Eq.refl true

private theorem verticesChecked661 : (letI := codeOrder code661; vertexVector code661.Vertex) = vertices661 :=
  vertexVector_of_increasing code661 vertices661 increasing661

private theorem edgesChecked661 : ((orderedEdges code661) == edges661) = true := Eq.refl true

private theorem adjRaw661 : ((predecessorsFrom code661 vertices661 edges661).toList == adj661.toList) = true := Eq.refl true

private theorem adjChecked661 : (letI := codeOrder code661; indexedPredecessors code661.graph) = adj661 := by
  rw [← predecessorsFrom_eq, verticesChecked661, beq_iff_eq.mp edgesChecked661]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw661)

private theorem serial661 : serialCode code661 = [18, 289, 306, 547, 819] := Eq.refl [18, 289, 306, 547, 819]

private theorem decoded661 : decodeKey 4 [18, 289, 306, 547, 819] = some code661 := by
  rw [← serial661]
  exact decodeKey_serial code661 (by decide) (by decide +kernel)

private def code662 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[3, 0, 0, 3, 5].get⟩

private def adj662 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 5, 6], [1, 6], [2, 7, 9], [2, 10, 14], [2, 3], [4, 8], [7, 9], [4, 8], [5, 11], [10, 12], [11, 13], [12, 14], [5, 13]]

private def witness662 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (5, 1), (3, 1), (6, 1), (7, 2), (6, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (4, 1), (2, 1), (5, 1), (6, 2), (5, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (2, 2), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 2), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (2, 2), (4, 2), (4, 2), (1, 1), (0, 1), (1, 1), (5, 2), (6, 2), (7, 4), (6, 2), (5, 2)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 2), (1, 1), (0, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (4, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (5, 2), (3, 2), (5, 2), (6, 2), (7, 4), (6, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (4, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled662 : Vector Nat 15 := #v[0, 52, 256, 96, 134, 188, 132, 24, 2, 24, 62, 26, 8, 26, 62]

private theorem bfs662 : bfsCheck 15 (adjData adj662) (witnessData witness662) = true := Eq.refl true

private theorem scores662 : scoresCheck 15 4 (witnessData witness662) scaled662.toList = true := Eq.refl true

private theorem margin662 : marginCheck 15 (adjData adj662) scaled662.toList = true := Eq.refl true

private def vertices662 : Vector code662.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code662.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code662.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code662.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code662.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code662.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code662.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code662.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code662.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code662.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code662.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code662.extra 4))⟩]

private def edges662 : List (code662.Vertex × code662.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code662.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code662.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code662.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code662.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code662.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code662.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code662.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code662.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code662.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code662.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code662.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code662.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code662.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code662.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code662.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code662.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code662.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code662.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code662.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code662.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code662.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code662.extra 4))⟩, Sum.inl 3)]

private theorem increasing662 : MostafaCompact.increasing (vertices662.toList.map (vertexKey code662)) = true := Eq.refl true

private theorem verticesChecked662 : (letI := codeOrder code662; vertexVector code662.Vertex) = vertices662 :=
  vertexVector_of_increasing code662 vertices662 increasing662

private theorem edgesChecked662 : ((orderedEdges code662) == edges662) = true := Eq.refl true

private theorem adjRaw662 : ((predecessorsFrom code662 vertices662 edges662).toList == adj662.toList) = true := Eq.refl true

private theorem adjChecked662 : (letI := codeOrder code662; indexedPredecessors code662.graph) = adj662 := by
  rw [← predecessorsFrom_eq, verticesChecked662, beq_iff_eq.mp edgesChecked662]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw662)

private theorem serial662 : serialCode code662 = [19, 288, 304, 547, 821] := Eq.refl [19, 288, 304, 547, 821]

private theorem decoded662 : decodeKey 4 [19, 288, 304, 547, 821] = some code662 := by
  rw [← serial662]
  exact decodeKey_serial code662 (by decide) (by decide +kernel)

private def code663 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[3, 0, 0, 4, 4].get⟩

private def adj663 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 5, 6], [1, 6], [2, 7, 10], [2, 11, 14], [2, 3], [4, 8], [7, 9], [8, 10], [4, 9], [5, 12], [11, 13], [12, 14], [5, 13]]

private def witness663 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (5, 1), (3, 1), (6, 1), (7, 1), (7, 1), (6, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (4, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (4, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (4, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled663 : Vector Nat 15 := #v[0, 13, 65, 24, 41, 41, 33, 11, 1, 1, 11, 11, 1, 1, 11]

private theorem bfs663 : bfsCheck 15 (adjData adj663) (witnessData witness663) = true := Eq.refl true

private theorem scores663 : scoresCheck 15 1 (witnessData witness663) scaled663.toList = true := Eq.refl true

private theorem margin663 : marginCheck 15 (adjData adj663) scaled663.toList = true := Eq.refl true

private def vertices663 : Vector code663.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code663.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code663.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code663.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code663.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code663.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code663.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code663.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code663.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code663.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code663.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code663.extra 4))⟩]

private def edges663 : List (code663.Vertex × code663.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code663.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code663.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code663.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code663.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code663.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code663.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code663.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code663.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code663.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code663.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code663.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code663.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code663.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code663.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code663.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code663.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code663.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code663.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code663.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code663.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code663.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code663.extra 4))⟩, Sum.inl 3)]

private theorem increasing663 : MostafaCompact.increasing (vertices663.toList.map (vertexKey code663)) = true := Eq.refl true

private theorem verticesChecked663 : (letI := codeOrder code663; vertexVector code663.Vertex) = vertices663 :=
  vertexVector_of_increasing code663 vertices663 increasing663

private theorem edgesChecked663 : ((orderedEdges code663) == edges663) = true := Eq.refl true

private theorem adjRaw663 : ((predecessorsFrom code663 vertices663 edges663).toList == adj663.toList) = true := Eq.refl true

private theorem adjChecked663 : (letI := codeOrder code663; indexedPredecessors code663.graph) = adj663 := by
  rw [← predecessorsFrom_eq, verticesChecked663, beq_iff_eq.mp edgesChecked663]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw663)

private theorem serial663 : serialCode code663 = [19, 288, 304, 548, 820] := Eq.refl [19, 288, 304, 548, 820]

private theorem decoded663 : decodeKey 4 [19, 288, 304, 548, 820] = some code663 := by
  rw [← serial663]
  exact decodeKey_serial code663 (by decide) (by decide +kernel)

private def code664 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[3, 0, 1, 3, 4].get⟩

private def adj664 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 8, 10], [7, 11, 14], [2, 3], [2, 5], [4, 9], [8, 10], [4, 9], [5, 12], [11, 13], [12, 14], [5, 13]]

private def witness664 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (6, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (5, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 2), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (0, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (4, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 2), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (2, 2), (5, 2), (4, 2), (4, 2), (1, 1), (0, 1), (1, 1), (6, 2), (7, 2), (7, 2), (6, 2)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (4, 1), (3, 1), (3, 1), (2, 2), (1, 1), (0, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (4, 1), (1, 1), (4, 1), (2, 1), (5, 1), (6, 2), (5, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (5, 1), (2, 1), (5, 1), (3, 1), (6, 1), (7, 2), (6, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (5, 1), (2, 1), (5, 1), (3, 1), (6, 1), (7, 2), (6, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (4, 1), (1, 1), (4, 1), (2, 1), (5, 1), (6, 2), (5, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled664 : Vector Nat 15 := #v[0, 26, 128, 48, 67, 82, 66, 90, 12, 1, 12, 22, 2, 2, 22]

private theorem bfs664 : bfsCheck 15 (adjData adj664) (witnessData witness664) = true := Eq.refl true

private theorem scores664 : scoresCheck 15 2 (witnessData witness664) scaled664.toList = true := Eq.refl true

private theorem margin664 : marginCheck 15 (adjData adj664) scaled664.toList = true := Eq.refl true

private def vertices664 : Vector code664.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code664.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code664.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code664.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code664.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code664.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code664.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code664.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code664.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code664.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code664.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code664.extra 4))⟩]

private def edges664 : List (code664.Vertex × code664.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code664.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code664.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code664.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code664.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code664.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code664.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code664.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code664.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code664.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code664.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code664.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code664.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code664.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code664.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code664.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code664.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code664.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code664.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code664.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code664.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code664.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code664.extra 4))⟩, Sum.inl 3)]

private theorem increasing664 : MostafaCompact.increasing (vertices664.toList.map (vertexKey code664)) = true := Eq.refl true

private theorem verticesChecked664 : (letI := codeOrder code664; vertexVector code664.Vertex) = vertices664 :=
  vertexVector_of_increasing code664 vertices664 increasing664

private theorem edgesChecked664 : ((orderedEdges code664) == edges664) = true := Eq.refl true

private theorem adjRaw664 : ((predecessorsFrom code664 vertices664 edges664).toList == adj664.toList) = true := Eq.refl true

private theorem adjChecked664 : (letI := codeOrder code664; indexedPredecessors code664.graph) = adj664 := by
  rw [← predecessorsFrom_eq, verticesChecked664, beq_iff_eq.mp edgesChecked664]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw664)

private theorem serial664 : serialCode code664 = [19, 288, 305, 547, 820] := Eq.refl [19, 288, 305, 547, 820]

private theorem decoded664 : decodeKey 4 [19, 288, 305, 547, 820] = some code664 := by
  rw [← serial664]
  exact decodeKey_serial code664 (by decide) (by decide +kernel)

private def code665 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[3, 0, 1, 4, 3].get⟩

private def adj665 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 8, 11], [7, 12, 14], [2, 3], [2, 5], [4, 9], [8, 10], [9, 11], [4, 10], [5, 13], [12, 14], [5, 13]]

private def witness665 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (6, 1), (3, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (5, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (0, 1), (3, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (4, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (5, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (6, 1), (7, 2), (6, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (5, 1), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (6, 1), (7, 2), (6, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (4, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (5, 1), (6, 2), (5, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (4, 1), (1, 1), (4, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (5, 2), (2, 2), (5, 2), (3, 2), (6, 2), (7, 2), (7, 2), (6, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (4, 1), (1, 1), (4, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled665 : Vector Nat 15 := #v[0, 26, 130, 48, 82, 67, 66, 80, 22, 2, 2, 22, 12, 1, 12]

private theorem bfs665 : bfsCheck 15 (adjData adj665) (witnessData witness665) = true := Eq.refl true

private theorem scores665 : scoresCheck 15 2 (witnessData witness665) scaled665.toList = true := Eq.refl true

private theorem margin665 : marginCheck 15 (adjData adj665) scaled665.toList = true := Eq.refl true

private def vertices665 : Vector code665.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code665.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code665.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code665.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code665.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code665.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code665.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code665.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code665.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code665.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code665.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code665.extra 4))⟩]

private def edges665 : List (code665.Vertex × code665.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code665.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code665.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code665.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code665.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code665.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code665.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code665.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code665.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code665.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code665.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code665.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code665.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code665.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code665.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code665.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code665.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code665.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code665.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code665.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code665.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code665.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code665.extra 4))⟩, Sum.inl 3)]

private theorem increasing665 : MostafaCompact.increasing (vertices665.toList.map (vertexKey code665)) = true := Eq.refl true

private theorem verticesChecked665 : (letI := codeOrder code665; vertexVector code665.Vertex) = vertices665 :=
  vertexVector_of_increasing code665 vertices665 increasing665

private theorem edgesChecked665 : ((orderedEdges code665) == edges665) = true := Eq.refl true

private theorem adjRaw665 : ((predecessorsFrom code665 vertices665 edges665).toList == adj665.toList) = true := Eq.refl true

private theorem adjChecked665 : (letI := codeOrder code665; indexedPredecessors code665.graph) = adj665 := by
  rw [← predecessorsFrom_eq, verticesChecked665, beq_iff_eq.mp edgesChecked665]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw665)

private theorem serial665 : serialCode code665 = [19, 288, 305, 548, 819] := Eq.refl [19, 288, 305, 548, 819]

private theorem decoded665 : decodeKey 4 [19, 288, 305, 548, 819] = some code665 := by
  rw [← serial665]
  exact decodeKey_serial code665 (by decide) (by decide +kernel)

private def code666 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[3, 0, 2, 3, 3].get⟩

private def adj666 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 9, 11], [8, 12, 14], [2, 3], [2, 8], [5, 7], [4, 10], [9, 11], [4, 10], [5, 13], [12, 14], [5, 13]]

private def witness666 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (7, 1), (3, 1), (5, 1), (6, 1), (6, 1), (7, 2), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (6, 1), (2, 1), (4, 1), (5, 1), (5, 1), (6, 2), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (1, 1), (2, 1), (2, 1), (3, 2), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (5, 1), (1, 1), (3, 1), (4, 1), (4, 1), (5, 2), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (4, 1), (2, 1), (2, 1), (3, 1), (1, 1), (2, 2), (1, 1), (5, 1), (6, 2), (5, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (4, 1), (0, 1), (4, 1), (2, 1), (1, 1), (5, 1), (6, 2), (5, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (4, 1), (0, 1), (2, 1), (3, 1), (3, 1), (4, 2), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (1, 1), (3, 1), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (5, 1), (3, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 2), (6, 1), (7, 2), (6, 1)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (2, 2), (6, 2), (4, 2), (4, 2), (5, 2), (1, 1), (0, 1), (1, 1), (7, 2), (8, 4), (7, 2)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (5, 1), (3, 1), (3, 1), (4, 1), (2, 2), (1, 1), (0, 1), (6, 1), (7, 2), (6, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (5, 1), (1, 1), (5, 1), (3, 1), (2, 1), (6, 1), (7, 2), (6, 1), (0, 1), (1, 1), (2, 2)], #v[(9, 2), (8, 2), (5, 2), (7, 2), (6, 2), (2, 2), (6, 2), (4, 2), (3, 2), (7, 2), (8, 4), (7, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (5, 1), (1, 1), (5, 1), (3, 1), (2, 1), (6, 1), (7, 2), (6, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled666 : Vector Nat 15 := #v[0, 52, 256, 96, 134, 134, 132, 180, 160, 24, 2, 24, 24, 2, 24]

private theorem bfs666 : bfsCheck 15 (adjData adj666) (witnessData witness666) = true := Eq.refl true

private theorem scores666 : scoresCheck 15 4 (witnessData witness666) scaled666.toList = true := Eq.refl true

private theorem margin666 : marginCheck 15 (adjData adj666) scaled666.toList = true := Eq.refl true

private def vertices666 : Vector code666.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code666.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code666.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code666.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code666.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code666.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code666.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code666.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code666.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code666.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code666.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code666.extra 4))⟩]

private def edges666 : List (code666.Vertex × code666.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code666.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code666.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code666.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code666.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code666.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code666.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code666.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code666.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code666.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code666.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code666.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code666.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code666.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code666.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code666.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code666.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code666.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code666.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code666.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code666.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code666.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code666.extra 4))⟩, Sum.inl 3)]

private theorem increasing666 : MostafaCompact.increasing (vertices666.toList.map (vertexKey code666)) = true := Eq.refl true

private theorem verticesChecked666 : (letI := codeOrder code666; vertexVector code666.Vertex) = vertices666 :=
  vertexVector_of_increasing code666 vertices666 increasing666

private theorem edgesChecked666 : ((orderedEdges code666) == edges666) = true := Eq.refl true

private theorem adjRaw666 : ((predecessorsFrom code666 vertices666 edges666).toList == adj666.toList) = true := Eq.refl true

private theorem adjChecked666 : (letI := codeOrder code666; indexedPredecessors code666.graph) = adj666 := by
  rw [← predecessorsFrom_eq, verticesChecked666, beq_iff_eq.mp edgesChecked666]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw666)

private theorem serial666 : serialCode code666 = [19, 288, 306, 547, 819] := Eq.refl [19, 288, 306, 547, 819]

private theorem decoded666 : decodeKey 4 [19, 288, 306, 547, 819] = some code666 := by
  rw [← serial666]
  exact decodeKey_serial code666 (by decide) (by decide +kernel)

private def code667 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[3, 1, 1, 3, 3].get⟩

private def adj667 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [5, 7, 8], [1, 7], [5, 9, 11], [2, 4], [8, 12, 14], [2, 3], [2, 6], [4, 10], [9, 11], [4, 10], [6, 13], [12, 14], [6, 13]]

private def witness667 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 1), (5, 1), (6, 1), (3, 1), (5, 1), (7, 1), (8, 2), (7, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (4, 1), (5, 1), (2, 1), (4, 1), (6, 1), (7, 2), (6, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (3, 1), (4, 1), (1, 1), (3, 1), (5, 1), (6, 2), (5, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (4, 1), (3, 1), (3, 1), (1, 1), (2, 2), (1, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (2, 1), (3, 2), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (4, 1), (3, 1), (0, 1), (3, 1), (1, 1), (5, 1), (6, 2), (5, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (5, 2), (4, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (2, 1), (5, 1), (4, 1), (4, 1), (0, 1), (1, 1), (2, 2), (6, 1), (7, 2), (6, 1)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (2, 2), (3, 2), (6, 2), (5, 2), (5, 2), (1, 1), (0, 1), (1, 1), (7, 2), (8, 4), (7, 2)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (2, 1), (5, 1), (4, 1), (4, 1), (2, 2), (1, 1), (0, 1), (6, 1), (7, 2), (6, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (5, 1), (4, 1), (1, 1), (4, 1), (2, 1), (6, 1), (7, 2), (6, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (6, 2), (5, 2), (2, 2), (5, 2), (3, 2), (7, 2), (8, 4), (7, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (5, 1), (4, 1), (1, 1), (4, 1), (2, 1), (6, 1), (7, 2), (6, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled667 : Vector Nat 15 := #v[0, 52, 260, 96, 134, 160, 134, 132, 160, 24, 2, 24, 24, 2, 24]

private theorem bfs667 : bfsCheck 15 (adjData adj667) (witnessData witness667) = true := Eq.refl true

private theorem scores667 : scoresCheck 15 4 (witnessData witness667) scaled667.toList = true := Eq.refl true

private theorem margin667 : marginCheck 15 (adjData adj667) scaled667.toList = true := Eq.refl true

private def vertices667 : Vector code667.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code667.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code667.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code667.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code667.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code667.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code667.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code667.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code667.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code667.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code667.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code667.extra 4))⟩]

private def edges667 : List (code667.Vertex × code667.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code667.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code667.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code667.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code667.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code667.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code667.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code667.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code667.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code667.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code667.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code667.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code667.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code667.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code667.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code667.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code667.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code667.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code667.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code667.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code667.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code667.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code667.extra 4))⟩, Sum.inl 3)]

private theorem increasing667 : MostafaCompact.increasing (vertices667.toList.map (vertexKey code667)) = true := Eq.refl true

private theorem verticesChecked667 : (letI := codeOrder code667; vertexVector code667.Vertex) = vertices667 :=
  vertexVector_of_increasing code667 vertices667 increasing667

private theorem edgesChecked667 : ((orderedEdges code667) == edges667) = true := Eq.refl true

private theorem adjRaw667 : ((predecessorsFrom code667 vertices667 edges667).toList == adj667.toList) = true := Eq.refl true

private theorem adjChecked667 : (letI := codeOrder code667; indexedPredecessors code667.graph) = adj667 := by
  rw [← predecessorsFrom_eq, verticesChecked667, beq_iff_eq.mp edgesChecked667]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw667)

private theorem serial667 : serialCode code667 = [19, 289, 305, 547, 819] := Eq.refl [19, 289, 305, 547, 819]

private theorem decoded667 : decodeKey 4 [19, 289, 305, 547, 819] = some code667 := by
  rw [← serial667]
  exact decodeKey_serial code667 (by decide) (by decide +kernel)

private def code668 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[4, 0, 0, 3, 4].get⟩

private def adj668 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 5, 7], [1, 6], [2, 8, 10], [2, 11, 14], [3, 7], [2, 6], [4, 9], [8, 10], [4, 9], [5, 12], [11, 13], [12, 14], [5, 13]]

private def witness668 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (6, 1), (3, 1), (4, 1), (7, 1), (8, 2), (7, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (5, 1), (2, 1), (3, 1), (6, 1), (7, 2), (6, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (2, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (0, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (3, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(8, 2), (7, 2), (3, 2), (6, 2), (2, 2), (4, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1), (5, 2), (6, 2), (6, 2), (5, 2)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (3, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (3, 1), (1, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (4, 1), (2, 1), (5, 1), (4, 1), (5, 1), (6, 2), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (4, 1), (2, 1), (5, 1), (4, 1), (5, 1), (6, 2), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (3, 1), (1, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled668 : Vector Nat 15 := #v[0, 26, 130, 48, 67, 82, 66, 80, 12, 1, 12, 22, 2, 2, 22]

private theorem bfs668 : bfsCheck 15 (adjData adj668) (witnessData witness668) = true := Eq.refl true

private theorem scores668 : scoresCheck 15 2 (witnessData witness668) scaled668.toList = true := Eq.refl true

private theorem margin668 : marginCheck 15 (adjData adj668) scaled668.toList = true := Eq.refl true

private def vertices668 : Vector code668.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code668.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code668.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code668.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code668.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code668.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code668.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code668.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code668.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code668.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code668.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code668.extra 4))⟩]

private def edges668 : List (code668.Vertex × code668.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code668.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code668.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code668.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code668.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code668.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code668.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code668.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code668.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code668.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code668.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code668.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code668.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code668.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code668.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code668.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code668.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code668.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code668.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code668.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code668.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code668.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code668.extra 4))⟩, Sum.inl 3)]

private theorem increasing668 : MostafaCompact.increasing (vertices668.toList.map (vertexKey code668)) = true := Eq.refl true

private theorem verticesChecked668 : (letI := codeOrder code668; vertexVector code668.Vertex) = vertices668 :=
  vertexVector_of_increasing code668 vertices668 increasing668

private theorem edgesChecked668 : ((orderedEdges code668) == edges668) = true := Eq.refl true

private theorem adjRaw668 : ((predecessorsFrom code668 vertices668 edges668).toList == adj668.toList) = true := Eq.refl true

private theorem adjChecked668 : (letI := codeOrder code668; indexedPredecessors code668.graph) = adj668 := by
  rw [← predecessorsFrom_eq, verticesChecked668, beq_iff_eq.mp edgesChecked668]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw668)

private theorem serial668 : serialCode code668 = [20, 288, 304, 547, 820] := Eq.refl [20, 288, 304, 547, 820]

private theorem decoded668 : decodeKey 4 [20, 288, 304, 547, 820] = some code668 := by
  rw [← serial668]
  exact decodeKey_serial code668 (by decide) (by decide +kernel)

private def code669 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[4, 0, 1, 3, 3].get⟩

private def adj669 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 7, 8], [1, 6], [2, 9, 11], [7, 12, 14], [3, 8], [2, 5], [2, 6], [4, 10], [9, 11], [4, 10], [5, 13], [12, 14], [5, 13]]

private def witness669 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (7, 1), (3, 1), (6, 1), (4, 1), (7, 1), (8, 2), (7, 1), (8, 1), (9, 2), (8, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (6, 1), (2, 1), (5, 1), (3, 1), (6, 1), (7, 2), (6, 1), (7, 1), (8, 2), (7, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (5, 1), (1, 1), (4, 1), (2, 1), (5, 1), (6, 2), (5, 1), (6, 1), (7, 2), (6, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 2), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (3, 1), (0, 1), (4, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (0, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (1, 1), (3, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (4, 1), (4, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 2), (5, 1), (6, 2), (5, 1)], #v[(8, 2), (7, 2), (3, 2), (6, 2), (2, 2), (5, 2), (5, 2), (4, 2), (4, 2), (1, 1), (0, 1), (1, 1), (6, 2), (7, 4), (6, 2)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (4, 1), (4, 1), (3, 1), (3, 1), (2, 2), (1, 1), (0, 1), (5, 1), (6, 2), (5, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (4, 1), (1, 1), (5, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (0, 1), (1, 1), (2, 2)], #v[(9, 2), (8, 2), (4, 2), (7, 2), (5, 2), (2, 2), (6, 2), (3, 2), (5, 2), (6, 2), (7, 4), (6, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (4, 1), (1, 1), (5, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled669 : Vector Nat 15 := #v[0, 52, 260, 96, 134, 134, 132, 160, 160, 24, 2, 24, 24, 2, 24]

private theorem bfs669 : bfsCheck 15 (adjData adj669) (witnessData witness669) = true := Eq.refl true

private theorem scores669 : scoresCheck 15 4 (witnessData witness669) scaled669.toList = true := Eq.refl true

private theorem margin669 : marginCheck 15 (adjData adj669) scaled669.toList = true := Eq.refl true

private def vertices669 : Vector code669.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code669.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code669.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code669.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code669.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code669.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code669.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code669.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code669.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code669.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code669.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code669.extra 4))⟩]

private def edges669 : List (code669.Vertex × code669.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code669.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code669.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code669.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code669.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code669.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code669.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code669.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code669.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code669.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code669.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code669.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code669.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code669.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code669.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code669.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code669.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code669.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code669.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code669.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code669.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code669.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code669.extra 4))⟩, Sum.inl 3)]

private theorem increasing669 : MostafaCompact.increasing (vertices669.toList.map (vertexKey code669)) = true := Eq.refl true

private theorem verticesChecked669 : (letI := codeOrder code669; vertexVector code669.Vertex) = vertices669 :=
  vertexVector_of_increasing code669 vertices669 increasing669

private theorem edgesChecked669 : ((orderedEdges code669) == edges669) = true := Eq.refl true

private theorem adjRaw669 : ((predecessorsFrom code669 vertices669 edges669).toList == adj669.toList) = true := Eq.refl true

private theorem adjChecked669 : (letI := codeOrder code669; indexedPredecessors code669.graph) = adj669 := by
  rw [← predecessorsFrom_eq, verticesChecked669, beq_iff_eq.mp edgesChecked669]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw669)

private theorem serial669 : serialCode code669 = [20, 288, 305, 547, 819] := Eq.refl [20, 288, 305, 547, 819]

private theorem decoded669 : decodeKey 4 [20, 288, 305, 547, 819] = some code669 := by
  rw [← serial669]
  exact decodeKey_serial code669 (by decide) (by decide +kernel)

private def code670 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[5, 0, 0, 3, 3].get⟩

private def adj670 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 5, 11], [1, 6], [2, 8, 10], [2, 12, 14], [3, 7], [6, 11], [4, 9], [8, 10], [4, 9], [2, 7], [5, 13], [12, 14], [5, 13]]

private def witness670 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (7, 1), (7, 1), (3, 1), (4, 1), (8, 1), (9, 2), (8, 1), (5, 1), (8, 1), (9, 2), (8, 1)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (6, 1), (6, 1), (2, 1), (3, 1), (7, 1), (8, 2), (7, 1), (4, 1), (7, 1), (8, 2), (7, 1)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (1, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (5, 1), (5, 1), (1, 1), (2, 1), (6, 1), (7, 2), (6, 1), (3, 1), (6, 1), (7, 2), (6, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (0, 1), (2, 1), (4, 1), (3, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (2, 1), (0, 1), (4, 1), (3, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (4, 1), (0, 1), (1, 1), (5, 1), (6, 2), (5, 1), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (1, 1), (3, 1), (5, 1), (4, 1), (0, 1), (1, 1), (2, 2), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(9, 2), (8, 2), (3, 2), (7, 2), (2, 2), (4, 2), (6, 2), (5, 2), (1, 1), (0, 1), (1, 1), (4, 2), (5, 2), (6, 4), (5, 2)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (1, 1), (3, 1), (5, 1), (4, 1), (2, 2), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (3, 1), (1, 1), (5, 1), (4, 1), (4, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(9, 2), (8, 2), (3, 2), (7, 2), (4, 2), (2, 2), (6, 2), (5, 2), (5, 2), (6, 4), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (3, 1), (1, 1), (5, 1), (4, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled670 : Vector Nat 15 := #v[0, 52, 256, 96, 134, 134, 132, 160, 24, 2, 24, 180, 24, 2, 24]

private theorem bfs670 : bfsCheck 15 (adjData adj670) (witnessData witness670) = true := Eq.refl true

private theorem scores670 : scoresCheck 15 4 (witnessData witness670) scaled670.toList = true := Eq.refl true

private theorem margin670 : marginCheck 15 (adjData adj670) scaled670.toList = true := Eq.refl true

private def vertices670 : Vector code670.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code670.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code670.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code670.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code670.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code670.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code670.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code670.extra 3))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code670.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code670.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code670.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code670.extra 4))⟩]

private def edges670 : List (code670.Vertex × code670.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code670.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code670.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code670.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code670.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code670.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code670.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code670.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code670.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code670.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code670.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code670.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code670.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code670.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code670.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code670.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code670.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code670.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code670.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code670.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code670.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code670.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code670.extra 4))⟩, Sum.inl 3)]

private theorem increasing670 : MostafaCompact.increasing (vertices670.toList.map (vertexKey code670)) = true := Eq.refl true

private theorem verticesChecked670 : (letI := codeOrder code670; vertexVector code670.Vertex) = vertices670 :=
  vertexVector_of_increasing code670 vertices670 increasing670

private theorem edgesChecked670 : ((orderedEdges code670) == edges670) = true := Eq.refl true

private theorem adjRaw670 : ((predecessorsFrom code670 vertices670 edges670).toList == adj670.toList) = true := Eq.refl true

private theorem adjChecked670 : (letI := codeOrder code670; indexedPredecessors code670.graph) = adj670 := by
  rw [← predecessorsFrom_eq, verticesChecked670, beq_iff_eq.mp edgesChecked670]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw670)

private theorem serial670 : serialCode code670 = [21, 288, 304, 547, 819] := Eq.refl [21, 288, 304, 547, 819]

private theorem decoded670 : decodeKey 4 [21, 288, 304, 547, 819] = some code670 := by
  rw [← serial670]
  exact decodeKey_serial code670 (by decide) (by decide +kernel)

private def code671 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 0, 0, 6].get⟩

private def adj671 : Vector (List (Fin 10)) 10 := #v[[1], [0, 2, 3], [1, 3, 4], [1, 2, 9], [2, 5], [4, 6], [5, 7], [6, 8], [7, 9], [3, 8]]

private def witness671 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(5, 1), (4, 1), (3, 1), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (4, 2), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled671 : Vector Nat 10 := #v[0, 16, 21, 21, 17, 13, 9, 9, 13, 17]

private theorem bfs671 : bfsCheck 10 (adjData adj671) (witnessData witness671) = true := Eq.refl true

private theorem scores671 : scoresCheck 10 2 (witnessData witness671) scaled671.toList = true := Eq.refl true

private theorem margin671 : marginCheck 10 (adjData adj671) scaled671.toList = true := Eq.refl true

private def vertices671 : Vector code671.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code671.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code671.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code671.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code671.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code671.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code671.extra 4))⟩]

private def edges671 : List (code671.Vertex × code671.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code671.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code671.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code671.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code671.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code671.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code671.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code671.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code671.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code671.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code671.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code671.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code671.extra 4))⟩, Sum.inl 3)]

private theorem increasing671 : MostafaCompact.increasing (vertices671.toList.map (vertexKey code671)) = true := Eq.refl true

private theorem verticesChecked671 : (letI := codeOrder code671; vertexVector code671.Vertex) = vertices671 :=
  vertexVector_of_increasing code671 vertices671 increasing671

private theorem edgesChecked671 : ((orderedEdges code671) == edges671) = true := Eq.refl true

private theorem adjRaw671 : ((predecessorsFrom code671 vertices671 edges671).toList == adj671.toList) = true := Eq.refl true

private theorem adjChecked671 : (letI := codeOrder code671; indexedPredecessors code671.graph) = adj671 := by
  rw [← predecessorsFrom_eq, verticesChecked671, beq_iff_eq.mp edgesChecked671]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw671)

private theorem serial671 : serialCode code671 = [16, 288, 304, 560, 566] := Eq.refl [16, 288, 304, 560, 566]

private theorem decoded671 : decodeKey 4 [16, 288, 304, 560, 566] = some code671 := by
  rw [← serial671]
  exact decodeKey_serial code671 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 660).take 12 = [[18, 289, 305, 547, 820], [18, 289, 306, 547, 819], [19, 288, 304, 547, 821], [19, 288, 304, 548, 820], [19, 288, 305, 547, 820], [19, 288, 305, 548, 819], [19, 288, 306, 547, 819], [19, 289, 305, 547, 819], [20, 288, 304, 547, 820], [20, 288, 305, 547, 819], [21, 288, 304, 547, 819], [16, 288, 304, 560, 566]] :=
  Eq.refl [[18, 289, 305, 547, 820], [18, 289, 306, 547, 819], [19, 288, 304, 547, 821], [19, 288, 304, 548, 820], [19, 288, 305, 547, 820], [19, 288, 305, 548, 819], [19, 288, 306, 547, 819], [19, 289, 305, 547, 819], [20, 288, 304, 547, 820], [20, 288, 305, 547, 819], [21, 288, 304, 547, 819], [16, 288, 304, 560, 566]]

theorem slice660 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 660 12 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded660 (MostafaFinal.strict_of_compact code660 adj660 witness660
    scaled660 2 adjChecked660.symm bfs660 scores660 margin660)
  (scoresOn_cons decoded661 (MostafaFinal.strict_of_compact code661 adj661 witness661
    scaled661 4 adjChecked661.symm bfs661 scores661 margin661)
  (scoresOn_cons decoded662 (MostafaFinal.strict_of_compact code662 adj662 witness662
    scaled662 4 adjChecked662.symm bfs662 scores662 margin662)
  (scoresOn_cons decoded663 (MostafaFinal.strict_of_compact code663 adj663 witness663
    scaled663 1 adjChecked663.symm bfs663 scores663 margin663)
  (scoresOn_cons decoded664 (MostafaFinal.strict_of_compact code664 adj664 witness664
    scaled664 2 adjChecked664.symm bfs664 scores664 margin664)
  (scoresOn_cons decoded665 (MostafaFinal.strict_of_compact code665 adj665 witness665
    scaled665 2 adjChecked665.symm bfs665 scores665 margin665)
  (scoresOn_cons decoded666 (MostafaFinal.strict_of_compact code666 adj666 witness666
    scaled666 4 adjChecked666.symm bfs666 scores666 margin666)
  (scoresOn_cons decoded667 (MostafaFinal.strict_of_compact code667 adj667 witness667
    scaled667 4 adjChecked667.symm bfs667 scores667 margin667)
  (scoresOn_cons decoded668 (MostafaFinal.strict_of_compact code668 adj668 witness668
    scaled668 2 adjChecked668.symm bfs668 scores668 margin668)
  (scoresOn_cons decoded669 (MostafaFinal.strict_of_compact code669 adj669 witness669
    scaled669 4 adjChecked669.symm bfs669 scores669 margin669)
  (scoresOn_cons decoded670 (MostafaFinal.strict_of_compact code670 adj670 witness670
    scaled670 4 adjChecked670.symm bfs670 scores670 margin670)
  (scoresOn_cons decoded671 (MostafaFinal.strict_of_compact code671 adj671 witness671
    scaled671 2 adjChecked671.symm bfs671 scores671 margin671)
  (scoresOn_nil 4)))))))))))))

end Orbit4At660N12
