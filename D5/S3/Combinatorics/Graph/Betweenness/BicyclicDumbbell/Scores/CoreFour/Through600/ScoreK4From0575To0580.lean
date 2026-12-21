/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through600/ScoreK4From0575To0580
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

namespace ScoreK4From0575To0580

private def code575 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 0, 2, 4, 4].get⟩
private def adj575 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 4], [1, 6, 9], [5, 10, 13], [1, 5], [3, 4], [2, 7], [6, 8], [7, 9], [2, 8], [3, 11], [10, 12], [11, 13], [3, 12]]
private def witness575 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (4, 1), (0, 1), (2, 1), (1, 1), (5, 1), (6, 1), (6, 1), (5, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (1, 1), (0, 1), (4, 1), (5, 1), (5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (5, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (2, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(4, 1), (3, 1), (2, 1), (6, 1), (4, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(4, 1), (3, 1), (2, 1), (6, 1), (4, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(3, 1), (2, 1), (1, 1), (5, 1), (3, 1), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(5, 1), (4, 1), (5, 1), (1, 1), (3, 1), (2, 1), (6, 1), (7, 1), (7, 1), (6, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (6, 1), (2, 1), (4, 1), (3, 1), (7, 1), (8, 1), (8, 1), (7, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (6, 1), (2, 1), (4, 1), (3, 1), (7, 1), (8, 1), (8, 1), (7, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (5, 1), (1, 1), (3, 1), (2, 1), (6, 1), (7, 1), (7, 1), (6, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled575 : Vector Nat 14 := #v[0, 47, 37, 37, 42, 40, 10, 1, 1, 10, 10, 1, 1, 10]
private def vertices575 : Vector code575.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code575.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code575.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code575.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code575.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code575.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code575.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code575.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code575.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code575.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code575.extra 4))⟩]
private def edges575 : List (code575.Vertex × code575.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code575.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code575.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code575.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code575.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code575.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code575.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code575.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code575.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code575.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code575.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code575.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code575.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code575.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code575.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code575.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code575.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code575.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code575.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code575.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code575.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw575 : bfsCheck 14 (adjData adj575) (witnessData witness575) = true :=
  Eq.refl true
private theorem scoresRaw575 : scoresCheck 14 1 (witnessData witness575) scaled575.toList = true :=
  Eq.refl true
private theorem marginRaw575 : marginCheck 14 (adjData adj575) scaled575.toList = true :=
  Eq.refl true
private theorem increasingRaw575 : increasing (vertices575.toList.map (vertexKey code575)) = true :=
  Eq.refl true
private theorem edgesRaw575 : ((orderedEdges code575) == edges575) = true :=
  Eq.refl true
private theorem adjRaw575 :
    ((predecessorsFrom code575 vertices575 edges575).toList == adj575.toList) = true :=
  Eq.refl true

private theorem adjChecked575 :
    (letI := codeOrder code575; indexedPredecessors code575.graph) = adj575 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code575 vertices575 increasingRaw575,
    beq_iff_eq.mp edgesRaw575]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw575)

private theorem strict575 :
    4 * codeD code575 < (Fintype.card code575.Vertex - 6) * codeC code575 :=
  MostafaFinal.strict_of_compact code575 adj575 witness575 scaled575 1
    adjChecked575.symm bfsRaw575 scoresRaw575 marginRaw575

private theorem decoded575 : decodeKey 4 [16, 288, 306, 548, 820] = some code575 := by
  have hserial : serialCode code575 = [16, 288, 306, 548, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code575 (by decide) (by decide +kernel)

private def code576 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 0, 2, 5, 3].get⟩
private def adj576 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 4], [1, 6, 10], [5, 11, 13], [1, 5], [3, 4], [2, 7], [6, 8], [7, 9], [8, 10], [2, 9], [3, 12], [11, 13], [3, 12]]
private def witness576 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (4, 1), (0, 1), (2, 1), (1, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (1, 1), (0, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (5, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (2, 1), (6, 1), (4, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2), (7, 1), (8, 2), (7, 1)], #v[(5, 2), (4, 2), (3, 2), (7, 2), (5, 2), (6, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (8, 2), (9, 4), (8, 2)], #v[(4, 1), (3, 1), (2, 1), (6, 1), (4, 1), (5, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1), (7, 1), (8, 2), (7, 1)], #v[(3, 1), (2, 1), (1, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 1), (4, 1), (5, 1), (1, 1), (3, 1), (2, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1), (0, 1), (1, 1), (2, 2)], #v[(6, 2), (5, 2), (6, 2), (2, 2), (4, 2), (3, 2), (7, 2), (8, 2), (9, 4), (8, 2), (7, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (5, 1), (1, 1), (3, 1), (2, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled576 : Vector Nat 14 := #v[0, 192, 168, 122, 160, 144, 56, 24, 8, 24, 56, 22, 2, 22]
private def vertices576 : Vector code576.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code576.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code576.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code576.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code576.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code576.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code576.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code576.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code576.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code576.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code576.extra 4))⟩]
private def edges576 : List (code576.Vertex × code576.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code576.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code576.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code576.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code576.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code576.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code576.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code576.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code576.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code576.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code576.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code576.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code576.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code576.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code576.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code576.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code576.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code576.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code576.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code576.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code576.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw576 : bfsCheck 14 (adjData adj576) (witnessData witness576) = true :=
  Eq.refl true
private theorem scoresRaw576 : scoresCheck 14 4 (witnessData witness576) scaled576.toList = true :=
  Eq.refl true
private theorem marginRaw576 : marginCheck 14 (adjData adj576) scaled576.toList = true :=
  Eq.refl true
private theorem increasingRaw576 : increasing (vertices576.toList.map (vertexKey code576)) = true :=
  Eq.refl true
private theorem edgesRaw576 : ((orderedEdges code576) == edges576) = true :=
  Eq.refl true
private theorem adjRaw576 :
    ((predecessorsFrom code576 vertices576 edges576).toList == adj576.toList) = true :=
  Eq.refl true

private theorem adjChecked576 :
    (letI := codeOrder code576; indexedPredecessors code576.graph) = adj576 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code576 vertices576 increasingRaw576,
    beq_iff_eq.mp edgesRaw576]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw576)

private theorem strict576 :
    4 * codeD code576 < (Fintype.card code576.Vertex - 6) * codeC code576 :=
  MostafaFinal.strict_of_compact code576 adj576 witness576 scaled576 4
    adjChecked576.symm bfsRaw576 scoresRaw576 marginRaw576

private theorem decoded576 : decodeKey 4 [16, 288, 306, 549, 819] = some code576 := by
  have hserial : serialCode code576 = [16, 288, 306, 549, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code576 (by decide) (by decide +kernel)

private def code577 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 0, 3, 3, 4].get⟩
private def adj577 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 4], [1, 7, 9], [6, 10, 13], [1, 5], [4, 6], [3, 5], [2, 8], [7, 9], [2, 8], [3, 11], [10, 12], [11, 13], [3, 12]]
private def witness577 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 2), (3, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 2), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (5, 1), (2, 1), (3, 1), (4, 1), (1, 1), (2, 2), (1, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(5, 1), (4, 1), (5, 1), (0, 1), (3, 1), (2, 1), (1, 1), (6, 1), (7, 2), (6, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (1, 1), (0, 1), (5, 1), (6, 2), (5, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (6, 1), (3, 1), (4, 1), (5, 1), (0, 1), (1, 1), (2, 2), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(4, 2), (3, 2), (2, 2), (7, 2), (4, 2), (5, 2), (6, 2), (1, 1), (0, 1), (1, 1), (8, 2), (9, 2), (9, 2), (8, 2)], #v[(3, 1), (2, 1), (1, 1), (6, 1), (3, 1), (4, 1), (5, 1), (2, 2), (1, 1), (0, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(6, 1), (5, 1), (6, 1), (1, 1), (4, 1), (3, 1), (2, 1), (7, 1), (8, 2), (7, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (7, 1), (2, 1), (5, 1), (4, 1), (3, 1), (8, 1), (9, 2), (8, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (7, 1), (2, 1), (5, 1), (4, 1), (3, 1), (8, 1), (9, 2), (8, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (6, 1), (1, 1), (4, 1), (3, 1), (2, 1), (7, 1), (8, 2), (7, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled577 : Vector Nat 14 := #v[0, 88, 61, 74, 84, 84, 80, 11, 1, 11, 20, 2, 2, 20]
private def vertices577 : Vector code577.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code577.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code577.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code577.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code577.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code577.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code577.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code577.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code577.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code577.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code577.extra 4))⟩]
private def edges577 : List (code577.Vertex × code577.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code577.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code577.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code577.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code577.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code577.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code577.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code577.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code577.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code577.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code577.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code577.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code577.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code577.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code577.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code577.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code577.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code577.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code577.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code577.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code577.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw577 : bfsCheck 14 (adjData adj577) (witnessData witness577) = true :=
  Eq.refl true
private theorem scoresRaw577 : scoresCheck 14 2 (witnessData witness577) scaled577.toList = true :=
  Eq.refl true
private theorem marginRaw577 : marginCheck 14 (adjData adj577) scaled577.toList = true :=
  Eq.refl true
private theorem increasingRaw577 : increasing (vertices577.toList.map (vertexKey code577)) = true :=
  Eq.refl true
private theorem edgesRaw577 : ((orderedEdges code577) == edges577) = true :=
  Eq.refl true
private theorem adjRaw577 :
    ((predecessorsFrom code577 vertices577 edges577).toList == adj577.toList) = true :=
  Eq.refl true

private theorem adjChecked577 :
    (letI := codeOrder code577; indexedPredecessors code577.graph) = adj577 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code577 vertices577 increasingRaw577,
    beq_iff_eq.mp edgesRaw577]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw577)

private theorem strict577 :
    4 * codeD code577 < (Fintype.card code577.Vertex - 6) * codeC code577 :=
  MostafaFinal.strict_of_compact code577 adj577 witness577 scaled577 2
    adjChecked577.symm bfsRaw577 scoresRaw577 marginRaw577

private theorem decoded577 : decodeKey 4 [16, 288, 307, 547, 820] = some code577 := by
  have hserial : serialCode code577 = [16, 288, 307, 547, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code577 (by decide) (by decide +kernel)

private def code578 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 0, 3, 4, 3].get⟩
private def adj578 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 4], [1, 7, 10], [6, 11, 13], [1, 5], [4, 6], [3, 5], [2, 8], [7, 9], [8, 10], [2, 9], [3, 12], [11, 13], [3, 12]]
private def witness578 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (4, 1), (3, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (5, 1), (2, 1), (3, 1), (4, 1), (1, 1), (2, 1), (2, 1), (1, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 1), (4, 1), (5, 1), (0, 1), (3, 1), (2, 1), (1, 1), (6, 1), (7, 1), (7, 1), (6, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (1, 1), (0, 1), (5, 1), (6, 1), (6, 1), (5, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (6, 1), (3, 1), (4, 1), (5, 1), (0, 1), (1, 1), (2, 1), (2, 1), (7, 1), (8, 2), (7, 1)], #v[(4, 1), (3, 1), (2, 1), (7, 1), (4, 1), (5, 1), (6, 1), (1, 1), (0, 1), (1, 1), (2, 1), (8, 1), (9, 2), (8, 1)], #v[(4, 1), (3, 1), (2, 1), (7, 1), (4, 1), (5, 1), (6, 1), (2, 1), (1, 1), (0, 1), (1, 1), (8, 1), (9, 2), (8, 1)], #v[(3, 1), (2, 1), (1, 1), (6, 1), (3, 1), (4, 1), (5, 1), (2, 1), (2, 1), (1, 1), (0, 1), (7, 1), (8, 2), (7, 1)], #v[(6, 1), (5, 1), (6, 1), (1, 1), (4, 1), (3, 1), (2, 1), (7, 1), (8, 1), (8, 1), (7, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (7, 2), (2, 2), (5, 2), (4, 2), (3, 2), (8, 2), (9, 2), (9, 2), (8, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (6, 1), (1, 1), (4, 1), (3, 1), (2, 1), (7, 1), (8, 1), (8, 1), (7, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled578 : Vector Nat 14 := #v[0, 94, 74, 61, 84, 80, 72, 20, 2, 2, 20, 11, 1, 11]
private def vertices578 : Vector code578.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code578.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code578.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code578.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code578.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code578.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code578.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code578.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code578.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code578.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code578.extra 4))⟩]
private def edges578 : List (code578.Vertex × code578.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code578.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code578.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code578.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code578.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code578.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code578.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code578.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code578.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code578.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code578.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code578.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code578.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code578.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code578.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code578.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code578.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code578.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code578.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code578.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code578.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw578 : bfsCheck 14 (adjData adj578) (witnessData witness578) = true :=
  Eq.refl true
private theorem scoresRaw578 : scoresCheck 14 2 (witnessData witness578) scaled578.toList = true :=
  Eq.refl true
private theorem marginRaw578 : marginCheck 14 (adjData adj578) scaled578.toList = true :=
  Eq.refl true
private theorem increasingRaw578 : increasing (vertices578.toList.map (vertexKey code578)) = true :=
  Eq.refl true
private theorem edgesRaw578 : ((orderedEdges code578) == edges578) = true :=
  Eq.refl true
private theorem adjRaw578 :
    ((predecessorsFrom code578 vertices578 edges578).toList == adj578.toList) = true :=
  Eq.refl true

private theorem adjChecked578 :
    (letI := codeOrder code578; indexedPredecessors code578.graph) = adj578 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code578 vertices578 increasingRaw578,
    beq_iff_eq.mp edgesRaw578]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw578)

private theorem strict578 :
    4 * codeD code578 < (Fintype.card code578.Vertex - 6) * codeC code578 :=
  MostafaFinal.strict_of_compact code578 adj578 witness578 scaled578 2
    adjChecked578.symm bfsRaw578 scoresRaw578 marginRaw578

private theorem decoded578 : decodeKey 4 [16, 288, 307, 548, 819] = some code578 := by
  have hserial : serialCode code578 = [16, 288, 307, 548, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code578 (by decide) (by decide +kernel)

private def code579 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 0, 4, 3, 3].get⟩
private def adj579 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 4], [1, 8, 10], [7, 11, 13], [1, 5], [4, 6], [5, 7], [3, 6], [2, 9], [8, 10], [2, 9], [3, 12], [11, 13], [3, 12]]
private def witness579 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (6, 1), (2, 1), (3, 1), (4, 1), (5, 1), (3, 1), (4, 2), (3, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (1, 1), (5, 1), (1, 1), (2, 1), (3, 1), (4, 1), (2, 1), (3, 2), (2, 1), (6, 1), (7, 2), (6, 1)], #v[(2, 1), (1, 1), (0, 1), (6, 1), (2, 1), (3, 1), (4, 1), (5, 1), (1, 1), (2, 2), (1, 1), (7, 1), (8, 2), (7, 1)], #v[(6, 1), (5, 1), (6, 1), (0, 1), (4, 1), (3, 1), (2, 1), (1, 1), (7, 1), (8, 2), (7, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 2), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (6, 2), (5, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (5, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (6, 1), (7, 2), (6, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (7, 1), (3, 1), (4, 1), (5, 1), (6, 1), (0, 1), (1, 1), (2, 2), (8, 1), (9, 2), (8, 1)], #v[(4, 2), (3, 2), (2, 2), (8, 2), (4, 2), (5, 2), (6, 2), (7, 2), (1, 1), (0, 1), (1, 1), (9, 2), (10, 4), (9, 2)], #v[(3, 1), (2, 1), (1, 1), (7, 1), (3, 1), (4, 1), (5, 1), (6, 1), (2, 2), (1, 1), (0, 1), (8, 1), (9, 2), (8, 1)], #v[(7, 1), (6, 1), (7, 1), (1, 1), (5, 1), (4, 1), (3, 1), (2, 1), (8, 1), (9, 2), (8, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 2), (7, 2), (8, 2), (2, 2), (6, 2), (5, 2), (4, 2), (3, 2), (9, 2), (10, 4), (9, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (7, 1), (1, 1), (5, 1), (4, 1), (3, 1), (2, 1), (8, 1), (9, 2), (8, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled579 : Vector Nat 14 := #v[0, 176, 122, 122, 168, 168, 160, 144, 22, 2, 22, 22, 2, 22]
private def vertices579 : Vector code579.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code579.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code579.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code579.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code579.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code579.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code579.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code579.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code579.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code579.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code579.extra 4))⟩]
private def edges579 : List (code579.Vertex × code579.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code579.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code579.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code579.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code579.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code579.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code579.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code579.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code579.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code579.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code579.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code579.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code579.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code579.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code579.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code579.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code579.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code579.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code579.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code579.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code579.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw579 : bfsCheck 14 (adjData adj579) (witnessData witness579) = true :=
  Eq.refl true
private theorem scoresRaw579 : scoresCheck 14 4 (witnessData witness579) scaled579.toList = true :=
  Eq.refl true
private theorem marginRaw579 : marginCheck 14 (adjData adj579) scaled579.toList = true :=
  Eq.refl true
private theorem increasingRaw579 : increasing (vertices579.toList.map (vertexKey code579)) = true :=
  Eq.refl true
private theorem edgesRaw579 : ((orderedEdges code579) == edges579) = true :=
  Eq.refl true
private theorem adjRaw579 :
    ((predecessorsFrom code579 vertices579 edges579).toList == adj579.toList) = true :=
  Eq.refl true

private theorem adjChecked579 :
    (letI := codeOrder code579; indexedPredecessors code579.graph) = adj579 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code579 vertices579 increasingRaw579,
    beq_iff_eq.mp edgesRaw579]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw579)

private theorem strict579 :
    4 * codeD code579 < (Fintype.card code579.Vertex - 6) * codeC code579 :=
  MostafaFinal.strict_of_compact code579 adj579 witness579 scaled579 4
    adjChecked579.symm bfsRaw579 scoresRaw579 marginRaw579

private theorem decoded579 : decodeKey 4 [16, 288, 308, 547, 819] = some code579 := by
  have hserial : serialCode code579 = [16, 288, 308, 547, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code579 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [16, 288, 306, 548, 820],
  [16, 288, 306, 549, 819],
  [16, 288, 307, 547, 820],
  [16, 288, 307, 548, 819],
  [16, 288, 308, 547, 819]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code575, code576, code577, code578, code579] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded575, decoded576, decoded577, decoded578, decoded579]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict575
  · exact strict576
  · exact strict577
  · exact strict578
  · exact strict579

end ScoreK4From0575To0580
