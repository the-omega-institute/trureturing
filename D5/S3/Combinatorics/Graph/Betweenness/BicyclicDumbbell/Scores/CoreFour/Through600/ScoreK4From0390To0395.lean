/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through600/ScoreK4From0390To0395
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/FourCorePrefix
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Certify strict native score inequalities for five four-core representatives. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.NormalizedMargin

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics
open MostafaIndexedAdjacency MostafaCompact
set_option maxRecDepth 40000
set_option maxHeartbeats 0

namespace ScoreK4From0390To0395

private def code390 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 2, 5, 1, 3].get⟩
private def adj390 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 6], [5, 10, 11], [1, 5], [10, 12, 14], [2, 3], [1, 7], [6, 8], [7, 9], [8, 11], [2, 4], [2, 9], [4, 13], [12, 14], [4, 13]]
private def witness390 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (0, 1), (3, 1), (6, 1), (6, 1), (5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (4, 1), (2, 1), (6, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (4, 1), (7, 1), (8, 2), (7, 1)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (6, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (3, 1), (7, 1), (8, 2), (7, 1)], #v[(4, 1), (3, 1), (3, 1), (4, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 1), (4, 1), (2, 1), (4, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (5, 1), (5, 1), (4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (5, 2), (4, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (4, 1), (7, 1), (7, 1), (6, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (2, 2), (5, 2), (8, 2), (8, 2), (7, 2), (6, 2), (3, 2), (5, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (4, 1), (7, 1), (7, 1), (6, 1), (5, 1), (2, 1), (4, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled390 : Vector Nat 15 := #v[0, 48, 104, 48, 67, 56, 18, 16, 24, 32, 80, 42, 12, 1, 12]
private def vertices390 : Vector code390.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code390.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code390.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code390.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code390.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code390.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code390.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code390.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code390.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code390.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code390.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code390.extra 4))⟩]
private def edges390 : List (code390.Vertex × code390.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code390.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code390.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code390.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code390.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code390.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code390.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code390.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code390.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code390.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code390.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code390.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code390.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code390.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code390.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code390.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code390.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code390.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code390.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code390.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code390.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code390.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code390.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw390 : bfsCheck 15 (adjData adj390) (witnessData witness390) = true :=
  Eq.refl true
private theorem scoresRaw390 : scoresCheck 15 2 (witnessData witness390) scaled390.toList = true :=
  Eq.refl true
private theorem marginRaw390 : marginCheck 15 (adjData adj390) scaled390.toList = true :=
  Eq.refl true
private theorem increasingRaw390 : increasing (vertices390.toList.map (vertexKey code390)) = true :=
  Eq.refl true
private theorem edgesRaw390 : ((orderedEdges code390) == edges390) = true :=
  Eq.refl true
private theorem adjRaw390 :
    ((predecessorsFrom code390 vertices390 edges390).toList == adj390.toList) = true :=
  Eq.refl true

private theorem adjChecked390 :
    (letI := codeOrder code390; indexedPredecessors code390.graph) = adj390 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code390 vertices390 increasingRaw390,
    beq_iff_eq.mp edgesRaw390]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw390)

private theorem strict390 :
    4 * codeD code390 < (Fintype.card code390.Vertex - 6) * codeC code390 :=
  MostafaFinal.strict_of_compact code390 adj390 witness390 scaled390 2
    adjChecked390.symm bfsRaw390 scoresRaw390 marginRaw390

private theorem decoded390 : decodeKey 4 [16, 290, 293, 561, 819] = some code390 := by
  have hserial : serialCode code390 = [16, 290, 293, 561, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code390 (by decide) (by decide +kernel)

private def code391 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 2, 6, 0, 3].get⟩
private def adj391 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 6], [4, 5, 14], [1, 5], [2, 11, 13], [2, 3], [1, 7], [6, 8], [7, 9], [8, 10], [9, 14], [4, 12], [11, 13], [4, 12], [2, 10]]
private def witness391 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (1, 1), (2, 2), (1, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1), (5, 2)], #v[(3, 1), (2, 1), (5, 2), (3, 1), (6, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (7, 2), (8, 4), (7, 2), (4, 1)], #v[(4, 1), (3, 1), (4, 1), (4, 1), (5, 1), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (6, 1), (7, 2), (6, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (5, 2), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (6, 2), (5, 1), (2, 1)], #v[(6, 2), (5, 2), (2, 1), (4, 1), (3, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1), (0, 1), (1, 1), (2, 2), (3, 1)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (2, 2), (4, 2), (7, 2), (8, 4), (7, 2), (6, 2), (5, 2), (1, 1), (0, 1), (1, 1), (4, 2)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1), (2, 2), (1, 1), (0, 1), (3, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (0, 1)]]
private def scaled391 : Vector Nat 15 := #v[0, 108, 198, 102, 134, 114, 54, 42, 46, 58, 72, 24, 2, 24, 90]
private def vertices391 : Vector code391.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code391.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code391.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code391.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code391.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code391.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code391.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code391.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code391.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code391.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code391.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code391.extra 2))⟩]
private def edges391 : List (code391.Vertex × code391.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code391.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code391.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code391.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code391.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code391.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code391.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code391.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code391.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code391.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code391.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code391.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code391.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code391.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code391.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code391.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code391.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code391.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code391.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code391.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code391.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code391.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code391.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw391 : bfsCheck 15 (adjData adj391) (witnessData witness391) = true :=
  Eq.refl true
private theorem scoresRaw391 : scoresCheck 15 4 (witnessData witness391) scaled391.toList = true :=
  Eq.refl true
private theorem marginRaw391 : marginCheck 15 (adjData adj391) scaled391.toList = true :=
  Eq.refl true
private theorem increasingRaw391 : increasing (vertices391.toList.map (vertexKey code391)) = true :=
  Eq.refl true
private theorem edgesRaw391 : ((orderedEdges code391) == edges391) = true :=
  Eq.refl true
private theorem adjRaw391 :
    ((predecessorsFrom code391 vertices391 edges391).toList == adj391.toList) = true :=
  Eq.refl true

private theorem adjChecked391 :
    (letI := codeOrder code391; indexedPredecessors code391.graph) = adj391 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code391 vertices391 increasingRaw391,
    beq_iff_eq.mp edgesRaw391]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw391)

private theorem strict391 :
    4 * codeD code391 < (Fintype.card code391.Vertex - 6) * codeC code391 :=
  MostafaFinal.strict_of_compact code391 adj391 witness391 scaled391 4
    adjChecked391.symm bfsRaw391 scoresRaw391 marginRaw391

private theorem decoded391 : decodeKey 4 [16, 290, 294, 560, 819] = some code391 := by
  have hserial : serialCode code391 = [16, 290, 294, 560, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code391 (by decide) (by decide +kernel)

private def code392 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 3, 3, 0, 5].get⟩
private def adj392 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 7], [4, 6, 9], [1, 5], [2, 10, 14], [3, 6], [2, 5], [1, 8], [7, 9], [2, 8], [4, 11], [10, 12], [11, 13], [12, 14], [4, 13]]
private def witness392 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (5, 2), (2, 1), (6, 2), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (7, 2), (8, 2), (9, 4), (8, 2), (7, 2)], #v[(1, 1), (0, 1), (4, 2), (1, 1), (5, 2), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (6, 2), (7, 2), (8, 4), (7, 2), (6, 2)], #v[(5, 2), (4, 2), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(6, 2), (5, 2), (1, 1), (4, 1), (0, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (4, 1), (3, 1), (4, 2), (0, 1), (1, 1), (2, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (4, 2), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(7, 2), (6, 2), (2, 1), (5, 1), (1, 1), (4, 1), (3, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 2), (7, 2), (3, 1), (6, 1), (2, 1), (5, 1), (4, 1), (6, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(9, 4), (8, 4), (4, 2), (7, 2), (3, 2), (6, 2), (5, 2), (7, 2), (6, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 2), (7, 2), (3, 1), (6, 1), (2, 1), (5, 1), (4, 1), (6, 1), (5, 1), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (2, 1), (5, 1), (1, 1), (4, 1), (3, 1), (5, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled392 : Vector Nat 15 := #v[0, 70, 210, 52, 188, 72, 92, 52, 72, 92, 62, 26, 8, 26, 62]
private def vertices392 : Vector code392.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code392.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code392.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code392.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code392.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code392.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code392.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code392.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code392.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code392.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code392.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code392.extra 4))⟩]
private def edges392 : List (code392.Vertex × code392.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code392.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code392.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code392.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code392.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code392.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code392.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code392.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code392.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code392.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code392.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code392.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code392.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code392.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code392.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code392.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code392.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code392.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code392.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code392.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code392.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code392.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code392.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw392 : bfsCheck 15 (adjData adj392) (witnessData witness392) = true :=
  Eq.refl true
private theorem scoresRaw392 : scoresCheck 15 4 (witnessData witness392) scaled392.toList = true :=
  Eq.refl true
private theorem marginRaw392 : marginCheck 15 (adjData adj392) scaled392.toList = true :=
  Eq.refl true
private theorem increasingRaw392 : increasing (vertices392.toList.map (vertexKey code392)) = true :=
  Eq.refl true
private theorem edgesRaw392 : ((orderedEdges code392) == edges392) = true :=
  Eq.refl true
private theorem adjRaw392 :
    ((predecessorsFrom code392 vertices392 edges392).toList == adj392.toList) = true :=
  Eq.refl true

private theorem adjChecked392 :
    (letI := codeOrder code392; indexedPredecessors code392.graph) = adj392 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code392 vertices392 increasingRaw392,
    beq_iff_eq.mp edgesRaw392]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw392)

private theorem strict392 :
    4 * codeD code392 < (Fintype.card code392.Vertex - 6) * codeC code392 :=
  MostafaFinal.strict_of_compact code392 adj392 witness392 scaled392 4
    adjChecked392.symm bfsRaw392 scoresRaw392 marginRaw392

private theorem decoded392 : decodeKey 4 [16, 291, 291, 560, 821] = some code392 := by
  have hserial : serialCode code392 = [16, 291, 291, 560, 821] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code392 (by decide) (by decide +kernel)

private def code393 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 3, 3, 1, 4].get⟩
private def adj393 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 7], [6, 9, 10], [1, 5], [10, 11, 14], [3, 6], [2, 5], [1, 8], [7, 9], [2, 8], [2, 4], [4, 12], [11, 13], [12, 14], [4, 13]]
private def witness393 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (5, 2), (2, 1), (7, 2), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (6, 2), (8, 2), (9, 2), (9, 2), (8, 2)], #v[(1, 1), (0, 1), (4, 2), (1, 1), (6, 2), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (5, 2), (7, 2), (8, 2), (8, 2), (7, 2)], #v[(5, 2), (4, 2), (0, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (5, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(7, 2), (6, 2), (2, 1), (5, 1), (0, 1), (4, 1), (3, 1), (5, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (4, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (1, 1), (0, 1), (4, 2), (3, 1), (2, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (5, 1), (3, 1), (4, 2), (0, 1), (1, 1), (2, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (1, 1), (4, 2), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(6, 2), (5, 2), (1, 1), (4, 1), (1, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(8, 2), (7, 2), (3, 1), (6, 1), (1, 1), (5, 1), (4, 1), (6, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(9, 2), (8, 2), (4, 1), (7, 1), (2, 1), (6, 1), (5, 1), (7, 1), (6, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 2), (8, 2), (4, 1), (7, 1), (2, 1), (6, 1), (5, 1), (7, 1), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 2), (7, 2), (3, 1), (6, 1), (1, 1), (5, 1), (4, 1), (6, 1), (5, 1), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled393 : Vector Nat 15 := #v[0, 35, 105, 26, 82, 36, 46, 26, 36, 46, 90, 22, 2, 2, 22]
private def vertices393 : Vector code393.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code393.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code393.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code393.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code393.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code393.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code393.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code393.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code393.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code393.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code393.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code393.extra 4))⟩]
private def edges393 : List (code393.Vertex × code393.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code393.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code393.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code393.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code393.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code393.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code393.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code393.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code393.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code393.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code393.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code393.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code393.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code393.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code393.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code393.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code393.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code393.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code393.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code393.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code393.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code393.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code393.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw393 : bfsCheck 15 (adjData adj393) (witnessData witness393) = true :=
  Eq.refl true
private theorem scoresRaw393 : scoresCheck 15 2 (witnessData witness393) scaled393.toList = true :=
  Eq.refl true
private theorem marginRaw393 : marginCheck 15 (adjData adj393) scaled393.toList = true :=
  Eq.refl true
private theorem increasingRaw393 : increasing (vertices393.toList.map (vertexKey code393)) = true :=
  Eq.refl true
private theorem edgesRaw393 : ((orderedEdges code393) == edges393) = true :=
  Eq.refl true
private theorem adjRaw393 :
    ((predecessorsFrom code393 vertices393 edges393).toList == adj393.toList) = true :=
  Eq.refl true

private theorem adjChecked393 :
    (letI := codeOrder code393; indexedPredecessors code393.graph) = adj393 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code393 vertices393 increasingRaw393,
    beq_iff_eq.mp edgesRaw393]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw393)

private theorem strict393 :
    4 * codeD code393 < (Fintype.card code393.Vertex - 6) * codeC code393 :=
  MostafaFinal.strict_of_compact code393 adj393 witness393 scaled393 2
    adjChecked393.symm bfsRaw393 scoresRaw393 marginRaw393

private theorem decoded393 : decodeKey 4 [16, 291, 291, 561, 820] = some code393 := by
  have hserial : serialCode code393 = [16, 291, 291, 561, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code393 (by decide) (by decide +kernel)

private def code394 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 3, 3, 2, 3].get⟩
private def adj394 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 7], [6, 9, 10], [1, 5], [11, 12, 14], [3, 6], [2, 5], [1, 8], [7, 9], [2, 8], [2, 11], [4, 10], [4, 13], [12, 14], [4, 13]]
private def witness394 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (5, 2), (2, 1), (8, 2), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (6, 2), (7, 2), (9, 2), (10, 4), (9, 2)], #v[(1, 1), (0, 1), (4, 2), (1, 1), (7, 2), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (5, 2), (6, 2), (8, 2), (9, 4), (8, 2)], #v[(5, 2), (4, 2), (0, 1), (3, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (6, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(8, 2), (7, 2), (3, 1), (6, 1), (0, 1), (5, 1), (4, 1), (6, 1), (5, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (5, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (4, 1), (1, 1), (0, 1), (4, 2), (3, 1), (2, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (6, 1), (3, 1), (4, 2), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(3, 1), (2, 1), (2, 1), (3, 1), (5, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (1, 1), (4, 2), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 2), (5, 2), (1, 1), (4, 1), (2, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 2), (6, 2), (2, 1), (5, 1), (1, 1), (4, 1), (3, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(9, 2), (8, 2), (4, 1), (7, 1), (1, 1), (6, 1), (5, 1), (7, 1), (6, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(10, 4), (9, 4), (5, 2), (8, 2), (2, 2), (7, 2), (6, 2), (8, 2), (7, 2), (6, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(9, 2), (8, 2), (4, 1), (7, 1), (1, 1), (6, 1), (5, 1), (7, 1), (6, 1), (5, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled394 : Vector Nat 15 := #v[0, 70, 210, 52, 134, 72, 92, 52, 72, 92, 180, 160, 24, 2, 24]
private def vertices394 : Vector code394.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code394.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code394.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code394.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code394.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code394.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code394.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code394.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code394.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code394.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code394.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code394.extra 4))⟩]
private def edges394 : List (code394.Vertex × code394.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code394.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code394.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code394.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code394.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code394.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code394.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code394.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code394.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code394.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code394.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code394.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code394.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code394.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code394.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code394.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code394.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code394.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code394.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code394.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code394.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code394.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code394.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw394 : bfsCheck 15 (adjData adj394) (witnessData witness394) = true :=
  Eq.refl true
private theorem scoresRaw394 : scoresCheck 15 4 (witnessData witness394) scaled394.toList = true :=
  Eq.refl true
private theorem marginRaw394 : marginCheck 15 (adjData adj394) scaled394.toList = true :=
  Eq.refl true
private theorem increasingRaw394 : increasing (vertices394.toList.map (vertexKey code394)) = true :=
  Eq.refl true
private theorem edgesRaw394 : ((orderedEdges code394) == edges394) = true :=
  Eq.refl true
private theorem adjRaw394 :
    ((predecessorsFrom code394 vertices394 edges394).toList == adj394.toList) = true :=
  Eq.refl true

private theorem adjChecked394 :
    (letI := codeOrder code394; indexedPredecessors code394.graph) = adj394 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code394 vertices394 increasingRaw394,
    beq_iff_eq.mp edgesRaw394]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw394)

private theorem strict394 :
    4 * codeD code394 < (Fintype.card code394.Vertex - 6) * codeC code394 :=
  MostafaFinal.strict_of_compact code394 adj394 witness394 scaled394 4
    adjChecked394.symm bfsRaw394 scoresRaw394 marginRaw394

private theorem decoded394 : decodeKey 4 [16, 291, 291, 562, 819] = some code394 := by
  have hserial : serialCode code394 = [16, 291, 291, 562, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code394 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [16, 290, 293, 561, 819],
  [16, 290, 294, 560, 819],
  [16, 291, 291, 560, 821],
  [16, 291, 291, 561, 820],
  [16, 291, 291, 562, 819]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code390, code391, code392, code393, code394] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded390, decoded391, decoded392, decoded393, decoded394]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict390
  · exact strict391
  · exact strict392
  · exact strict393
  · exact strict394

end ScoreK4From0390To0395
