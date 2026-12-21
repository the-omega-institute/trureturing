/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0160To0165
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

namespace ScoreK4From0160To0165

private def code160 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 4, 0, 3].get⟩
private def adj160 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 4, 6], [4, 5, 9], [2, 3], [3, 10, 12], [2, 7], [6, 8], [7, 9], [3, 8], [5, 11], [10, 12], [5, 11]]
private def witness160 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (5, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (5, 2), (3, 2), (4, 2), (2, 2), (6, 2), (6, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled160 : Vector Nat 13 := #v[0, 22, 54, 74, 46, 55, 14, 10, 14, 22, 10, 1, 10]
private def vertices160 : Vector code160.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code160.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code160.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code160.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code160.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code160.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code160.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code160.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code160.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code160.extra 4))⟩]
private def edges160 : List (code160.Vertex × code160.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code160.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code160.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code160.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code160.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code160.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code160.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code160.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code160.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code160.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code160.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code160.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code160.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code160.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code160.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code160.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code160.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code160.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code160.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw160 : bfsCheck 13 (adjData adj160) (witnessData witness160) = true :=
  Eq.refl true
private theorem scoresRaw160 : scoresCheck 13 2 (witnessData witness160) scaled160.toList = true :=
  Eq.refl true
private theorem marginRaw160 : marginCheck 13 (adjData adj160) scaled160.toList = true :=
  Eq.refl true
private theorem increasingRaw160 : increasing (vertices160.toList.map (vertexKey code160)) = true :=
  Eq.refl true
private theorem edgesRaw160 : ((orderedEdges code160) == edges160) = true :=
  Eq.refl true
private theorem adjRaw160 :
    ((predecessorsFrom code160 vertices160 edges160).toList == adj160.toList) = true :=
  Eq.refl true

private theorem adjChecked160 :
    (letI := codeOrder code160; indexedPredecessors code160.graph) = adj160 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code160 vertices160 increasingRaw160,
    beq_iff_eq.mp edgesRaw160]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw160)

private theorem strict160 :
    4 * codeD code160 < (Fintype.card code160.Vertex - 6) * codeC code160 :=
  MostafaFinal.strict_of_compact code160 adj160 witness160 scaled160 2
    adjChecked160.symm bfsRaw160 scoresRaw160 marginRaw160

private theorem decoded160 : decodeKey 4 [17, 289, 292, 560, 819] = some code160 := by
  have hserial : serialCode code160 = [17, 289, 292, 560, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code160 (by decide) (by decide +kernel)

private def code161 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 2, 2, 0, 4].get⟩
private def adj161 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 4, 7], [5, 6, 8], [2, 6], [3, 9, 12], [3, 4], [2, 8], [3, 7], [5, 10], [9, 11], [10, 12], [5, 11]]
private def witness161 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (5, 2), (3, 1), (6, 2), (4, 1), (3, 1), (4, 1), (7, 2), (8, 2), (8, 2), (7, 2)], #v[(1, 1), (0, 1), (1, 1), (4, 2), (2, 1), (5, 2), (3, 1), (2, 1), (3, 1), (6, 2), (7, 2), (7, 2), (6, 2)], #v[(2, 1), (1, 1), (0, 1), (3, 2), (1, 1), (4, 2), (2, 1), (1, 1), (2, 1), (5, 2), (6, 2), (6, 2), (5, 2)], #v[(5, 2), (4, 2), (3, 2), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 2), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(6, 2), (5, 2), (4, 2), (1, 1), (3, 1), (0, 1), (2, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 2), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 2), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(7, 2), (6, 2), (5, 2), (2, 1), (4, 1), (1, 1), (3, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(8, 2), (7, 2), (6, 2), (3, 1), (5, 1), (2, 1), (4, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 2), (7, 2), (6, 2), (3, 1), (5, 1), (2, 1), (4, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (5, 2), (2, 1), (4, 1), (1, 1), (3, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled161 : Vector Nat 13 := #v[0, 22, 44, 74, 25, 66, 31, 25, 31, 18, 2, 2, 18]
private def vertices161 : Vector code161.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code161.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code161.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code161.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code161.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code161.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code161.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code161.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code161.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code161.extra 4))⟩]
private def edges161 : List (code161.Vertex × code161.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code161.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code161.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code161.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code161.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code161.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code161.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code161.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code161.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code161.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code161.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code161.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code161.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code161.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code161.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code161.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code161.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code161.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code161.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw161 : bfsCheck 13 (adjData adj161) (witnessData witness161) = true :=
  Eq.refl true
private theorem scoresRaw161 : scoresCheck 13 2 (witnessData witness161) scaled161.toList = true :=
  Eq.refl true
private theorem marginRaw161 : marginCheck 13 (adjData adj161) scaled161.toList = true :=
  Eq.refl true
private theorem increasingRaw161 : increasing (vertices161.toList.map (vertexKey code161)) = true :=
  Eq.refl true
private theorem edgesRaw161 : ((orderedEdges code161) == edges161) = true :=
  Eq.refl true
private theorem adjRaw161 :
    ((predecessorsFrom code161 vertices161 edges161).toList == adj161.toList) = true :=
  Eq.refl true

private theorem adjChecked161 :
    (letI := codeOrder code161; indexedPredecessors code161.graph) = adj161 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code161 vertices161 increasingRaw161,
    beq_iff_eq.mp edgesRaw161]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw161)

private theorem strict161 :
    4 * codeD code161 < (Fintype.card code161.Vertex - 6) * codeC code161 :=
  MostafaFinal.strict_of_compact code161 adj161 witness161 scaled161 2
    adjChecked161.symm bfsRaw161 scoresRaw161 marginRaw161

private theorem decoded161 : decodeKey 4 [17, 290, 290, 560, 820] = some code161 := by
  have hserial : serialCode code161 = [17, 290, 290, 560, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code161 (by decide) (by decide +kernel)

private def code162 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 2, 2, 1, 3].get⟩
private def adj162 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 4, 7], [6, 8, 9], [2, 6], [9, 10, 12], [3, 4], [2, 8], [3, 7], [3, 5], [5, 11], [10, 12], [5, 11]]
private def witness162 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (5, 2), (3, 1), (7, 2), (4, 1), (3, 1), (4, 1), (6, 2), (8, 2), (9, 4), (8, 2)], #v[(1, 1), (0, 1), (1, 1), (4, 2), (2, 1), (6, 2), (3, 1), (2, 1), (3, 1), (5, 2), (7, 2), (8, 4), (7, 2)], #v[(2, 1), (1, 1), (0, 1), (3, 2), (1, 1), (5, 2), (2, 1), (1, 1), (2, 1), (4, 2), (6, 2), (7, 4), (6, 2)], #v[(5, 2), (4, 2), (3, 2), (0, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 2), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(7, 2), (6, 2), (5, 2), (2, 1), (4, 1), (0, 1), (3, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (0, 1), (3, 2), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (4, 1), (3, 2), (0, 1), (1, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 2), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 2), (5, 2), (4, 2), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 2), (7, 2), (6, 2), (3, 1), (5, 1), (1, 1), (4, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(9, 4), (8, 4), (7, 4), (4, 2), (6, 2), (2, 2), (5, 2), (6, 2), (5, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 2), (7, 2), (6, 2), (3, 1), (5, 1), (1, 1), (4, 1), (5, 1), (4, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled162 : Vector Nat 13 := #v[0, 44, 88, 148, 50, 110, 62, 50, 62, 128, 20, 2, 20]
private def vertices162 : Vector code162.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code162.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code162.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code162.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code162.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code162.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code162.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code162.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code162.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code162.extra 4))⟩]
private def edges162 : List (code162.Vertex × code162.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code162.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code162.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code162.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code162.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code162.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code162.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code162.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code162.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code162.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code162.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code162.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code162.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code162.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code162.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code162.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code162.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code162.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code162.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw162 : bfsCheck 13 (adjData adj162) (witnessData witness162) = true :=
  Eq.refl true
private theorem scoresRaw162 : scoresCheck 13 4 (witnessData witness162) scaled162.toList = true :=
  Eq.refl true
private theorem marginRaw162 : marginCheck 13 (adjData adj162) scaled162.toList = true :=
  Eq.refl true
private theorem increasingRaw162 : increasing (vertices162.toList.map (vertexKey code162)) = true :=
  Eq.refl true
private theorem edgesRaw162 : ((orderedEdges code162) == edges162) = true :=
  Eq.refl true
private theorem adjRaw162 :
    ((predecessorsFrom code162 vertices162 edges162).toList == adj162.toList) = true :=
  Eq.refl true

private theorem adjChecked162 :
    (letI := codeOrder code162; indexedPredecessors code162.graph) = adj162 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code162 vertices162 increasingRaw162,
    beq_iff_eq.mp edgesRaw162]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw162)

private theorem strict162 :
    4 * codeD code162 < (Fintype.card code162.Vertex - 6) * codeC code162 :=
  MostafaFinal.strict_of_compact code162 adj162 witness162 scaled162 4
    adjChecked162.symm bfsRaw162 scoresRaw162 marginRaw162

private theorem decoded162 : decodeKey 4 [17, 290, 290, 561, 819] = some code162 := by
  have hserial : serialCode code162 = [17, 290, 290, 561, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code162 (by decide) (by decide +kernel)

private def code163 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 2, 3, 0, 3].get⟩
private def adj163 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 4, 7], [5, 6, 9], [2, 6], [3, 10, 12], [3, 4], [2, 8], [7, 9], [3, 8], [5, 11], [10, 12], [5, 11]]
private def witness163 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (3, 1), (6, 1), (4, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 2), (7, 2), (6, 2), (3, 2), (5, 2), (2, 2), (4, 2), (6, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (5, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled163 : Vector Nat 13 := #v[0, 22, 46, 70, 38, 55, 42, 14, 18, 22, 10, 1, 10]
private def vertices163 : Vector code163.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code163.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code163.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code163.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code163.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code163.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code163.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code163.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code163.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code163.extra 4))⟩]
private def edges163 : List (code163.Vertex × code163.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code163.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code163.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code163.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code163.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code163.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code163.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code163.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code163.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code163.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code163.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code163.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code163.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code163.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code163.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code163.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code163.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code163.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code163.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw163 : bfsCheck 13 (adjData adj163) (witnessData witness163) = true :=
  Eq.refl true
private theorem scoresRaw163 : scoresCheck 13 2 (witnessData witness163) scaled163.toList = true :=
  Eq.refl true
private theorem marginRaw163 : marginCheck 13 (adjData adj163) scaled163.toList = true :=
  Eq.refl true
private theorem increasingRaw163 : increasing (vertices163.toList.map (vertexKey code163)) = true :=
  Eq.refl true
private theorem edgesRaw163 : ((orderedEdges code163) == edges163) = true :=
  Eq.refl true
private theorem adjRaw163 :
    ((predecessorsFrom code163 vertices163 edges163).toList == adj163.toList) = true :=
  Eq.refl true

private theorem adjChecked163 :
    (letI := codeOrder code163; indexedPredecessors code163.graph) = adj163 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code163 vertices163 increasingRaw163,
    beq_iff_eq.mp edgesRaw163]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw163)

private theorem strict163 :
    4 * codeD code163 < (Fintype.card code163.Vertex - 6) * codeC code163 :=
  MostafaFinal.strict_of_compact code163 adj163 witness163 scaled163 2
    adjChecked163.symm bfsRaw163 scoresRaw163 marginRaw163

private theorem decoded163 : decodeKey 4 [17, 290, 291, 560, 819] = some code163 := by
  have hserial : serialCode code163 = [17, 290, 291, 560, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code163 (by decide) (by decide +kernel)

private def code164 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 0, 2, 0, 5].get⟩
private def adj164 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 5, 7], [4, 8, 12], [2, 7], [4, 6], [5, 9], [8, 10], [9, 11], [10, 12], [5, 11]]
private def witness164 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (5, 2), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (4, 2), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 2), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 2), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 2), (3, 2), (0, 1), (1, 1), (4, 2), (5, 2), (6, 4), (5, 2), (4, 2)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (2, 1), (5, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (4, 2), (3, 2), (6, 4), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled164 : Vector Nat 13 := #v[0, 44, 122, 80, 152, 148, 8, 14, 50, 22, 8, 22, 50]
private def vertices164 : Vector code164.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code164.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code164.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code164.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code164.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code164.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code164.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code164.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code164.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code164.extra 4))⟩]
private def edges164 : List (code164.Vertex × code164.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code164.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code164.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code164.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code164.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code164.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code164.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code164.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code164.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code164.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code164.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code164.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code164.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code164.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code164.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code164.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code164.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code164.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code164.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw164 : bfsCheck 13 (adjData adj164) (witnessData witness164) = true :=
  Eq.refl true
private theorem scoresRaw164 : scoresCheck 13 4 (witnessData witness164) scaled164.toList = true :=
  Eq.refl true
private theorem marginRaw164 : marginCheck 13 (adjData adj164) scaled164.toList = true :=
  Eq.refl true
private theorem increasingRaw164 : increasing (vertices164.toList.map (vertexKey code164)) = true :=
  Eq.refl true
private theorem edgesRaw164 : ((orderedEdges code164) == edges164) = true :=
  Eq.refl true
private theorem adjRaw164 :
    ((predecessorsFrom code164 vertices164 edges164).toList == adj164.toList) = true :=
  Eq.refl true

private theorem adjChecked164 :
    (letI := codeOrder code164; indexedPredecessors code164.graph) = adj164 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code164 vertices164 increasingRaw164,
    beq_iff_eq.mp edgesRaw164]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw164)

private theorem strict164 :
    4 * codeD code164 < (Fintype.card code164.Vertex - 6) * codeC code164 :=
  MostafaFinal.strict_of_compact code164 adj164 witness164 scaled164 4
    adjChecked164.symm bfsRaw164 scoresRaw164 marginRaw164

private theorem decoded164 : decodeKey 4 [18, 288, 290, 560, 821] = some code164 := by
  have hserial : serialCode code164 = [18, 288, 290, 560, 821] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code164 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [17, 289, 292, 560, 819],
  [17, 290, 290, 560, 820],
  [17, 290, 290, 561, 819],
  [17, 290, 291, 560, 819],
  [18, 288, 290, 560, 821]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code160, code161, code162, code163, code164] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded160, decoded161, decoded162, decoded163, decoded164]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict160
  · exact strict161
  · exact strict162
  · exact strict163
  · exact strict164

end ScoreK4From0160To0165
