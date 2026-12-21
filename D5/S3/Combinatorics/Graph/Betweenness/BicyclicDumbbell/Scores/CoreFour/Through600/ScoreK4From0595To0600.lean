/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through600/ScoreK4From0595To0600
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

namespace ScoreK4From0595To0600

private def code595 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[1, 1, 2, 3, 3].get⟩
private def adj595 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 4, 6], [4, 8, 10], [2, 3], [7, 11, 13], [2, 7], [5, 6], [3, 9], [8, 10], [3, 9], [5, 12], [11, 13], [5, 12]]
private def witness595 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 2), (1, 1), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 2), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (5, 1), (4, 1), (0, 1), (2, 1), (1, 1), (6, 1), (7, 2), (6, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (1, 1), (1, 1), (0, 1), (5, 1), (6, 2), (5, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (6, 1), (4, 1), (5, 1), (0, 1), (1, 1), (2, 2), (7, 1), (8, 2), (7, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 2), (3, 2), (7, 2), (5, 2), (6, 2), (1, 1), (0, 1), (1, 1), (8, 2), (9, 4), (8, 2)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (6, 1), (4, 1), (5, 1), (2, 2), (1, 1), (0, 1), (7, 1), (8, 2), (7, 1)], #v[(6, 1), (5, 1), (4, 1), (6, 1), (5, 1), (1, 1), (3, 1), (2, 1), (7, 1), (8, 2), (7, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (5, 2), (7, 2), (6, 2), (2, 2), (4, 2), (3, 2), (8, 2), (9, 4), (8, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (6, 1), (5, 1), (1, 1), (3, 1), (2, 1), (7, 1), (8, 2), (7, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled595 : Vector Nat 14 := #v[0, 48, 208, 122, 144, 122, 160, 144, 22, 2, 22, 22, 2, 22]
private def vertices595 : Vector code595.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code595.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code595.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code595.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code595.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code595.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code595.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code595.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code595.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code595.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code595.extra 4))⟩]
private def edges595 : List (code595.Vertex × code595.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code595.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code595.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code595.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code595.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code595.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code595.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code595.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code595.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code595.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code595.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code595.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code595.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code595.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code595.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code595.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code595.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code595.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code595.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code595.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code595.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw595 : bfsCheck 14 (adjData adj595) (witnessData witness595) = true :=
  Eq.refl true
private theorem scoresRaw595 : scoresCheck 14 4 (witnessData witness595) scaled595.toList = true :=
  Eq.refl true
private theorem marginRaw595 : marginCheck 14 (adjData adj595) scaled595.toList = true :=
  Eq.refl true
private theorem increasingRaw595 : increasing (vertices595.toList.map (vertexKey code595)) = true :=
  Eq.refl true
private theorem edgesRaw595 : ((orderedEdges code595) == edges595) = true :=
  Eq.refl true
private theorem adjRaw595 :
    ((predecessorsFrom code595 vertices595 edges595).toList == adj595.toList) = true :=
  Eq.refl true

private theorem adjChecked595 :
    (letI := codeOrder code595; indexedPredecessors code595.graph) = adj595 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code595 vertices595 increasingRaw595,
    beq_iff_eq.mp edgesRaw595]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw595)

private theorem strict595 :
    4 * codeD code595 < (Fintype.card code595.Vertex - 6) * codeC code595 :=
  MostafaFinal.strict_of_compact code595 adj595 witness595 scaled595 4
    adjChecked595.symm bfsRaw595 scoresRaw595 marginRaw595

private theorem decoded595 : decodeKey 4 [17, 289, 306, 547, 819] = some code595 := by
  have hserial : serialCode code595 = [17, 289, 306, 547, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code595 (by decide) (by decide +kernel)

private def code596 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[2, 0, 0, 3, 5].get⟩
private def adj596 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [3, 4, 5], [1, 2], [2, 6, 8], [2, 9, 13], [4, 7], [6, 8], [4, 7], [5, 10], [9, 11], [10, 12], [11, 13], [5, 12]]
private def witness596 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (2, 2), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 2), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 2), (4, 2), (1, 1), (0, 1), (1, 1), (5, 2), (6, 2), (7, 4), (6, 2), (5, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (2, 2), (1, 1), (0, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 1), (2, 1), (5, 1), (6, 2), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (5, 2), (3, 2), (6, 2), (7, 4), (6, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 1), (2, 1), (5, 1), (6, 2), (5, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled596 : Vector Nat 14 := #v[0, 48, 216, 88, 122, 168, 22, 2, 22, 56, 24, 8, 24, 56]
private def vertices596 : Vector code596.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code596.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code596.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code596.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code596.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code596.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code596.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code596.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code596.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code596.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code596.extra 4))⟩]
private def edges596 : List (code596.Vertex × code596.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code596.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code596.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code596.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code596.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code596.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code596.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code596.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code596.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code596.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code596.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code596.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code596.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code596.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code596.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code596.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code596.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code596.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code596.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code596.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code596.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw596 : bfsCheck 14 (adjData adj596) (witnessData witness596) = true :=
  Eq.refl true
private theorem scoresRaw596 : scoresCheck 14 4 (witnessData witness596) scaled596.toList = true :=
  Eq.refl true
private theorem marginRaw596 : marginCheck 14 (adjData adj596) scaled596.toList = true :=
  Eq.refl true
private theorem increasingRaw596 : increasing (vertices596.toList.map (vertexKey code596)) = true :=
  Eq.refl true
private theorem edgesRaw596 : ((orderedEdges code596) == edges596) = true :=
  Eq.refl true
private theorem adjRaw596 :
    ((predecessorsFrom code596 vertices596 edges596).toList == adj596.toList) = true :=
  Eq.refl true

private theorem adjChecked596 :
    (letI := codeOrder code596; indexedPredecessors code596.graph) = adj596 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code596 vertices596 increasingRaw596,
    beq_iff_eq.mp edgesRaw596]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw596)

private theorem strict596 :
    4 * codeD code596 < (Fintype.card code596.Vertex - 6) * codeC code596 :=
  MostafaFinal.strict_of_compact code596 adj596 witness596 scaled596 4
    adjChecked596.symm bfsRaw596 scoresRaw596 marginRaw596

private theorem decoded596 : decodeKey 4 [18, 288, 304, 547, 821] = some code596 := by
  have hserial : serialCode code596 = [18, 288, 304, 547, 821] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code596 (by decide) (by decide +kernel)

private def code597 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[2, 0, 0, 4, 4].get⟩
private def adj597 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [3, 4, 5], [1, 2], [2, 6, 9], [2, 10, 13], [4, 7], [6, 8], [7, 9], [4, 8], [5, 11], [10, 12], [11, 13], [5, 12]]
private def witness597 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled597 : Vector Nat 14 := #v[0, 12, 55, 22, 37, 37, 10, 1, 1, 10, 10, 1, 1, 10]
private def vertices597 : Vector code597.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code597.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code597.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code597.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code597.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code597.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code597.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code597.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code597.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code597.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code597.extra 4))⟩]
private def edges597 : List (code597.Vertex × code597.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code597.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code597.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code597.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code597.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code597.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code597.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code597.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code597.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code597.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code597.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code597.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code597.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code597.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code597.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code597.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code597.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code597.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code597.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code597.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code597.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw597 : bfsCheck 14 (adjData adj597) (witnessData witness597) = true :=
  Eq.refl true
private theorem scoresRaw597 : scoresCheck 14 1 (witnessData witness597) scaled597.toList = true :=
  Eq.refl true
private theorem marginRaw597 : marginCheck 14 (adjData adj597) scaled597.toList = true :=
  Eq.refl true
private theorem increasingRaw597 : increasing (vertices597.toList.map (vertexKey code597)) = true :=
  Eq.refl true
private theorem edgesRaw597 : ((orderedEdges code597) == edges597) = true :=
  Eq.refl true
private theorem adjRaw597 :
    ((predecessorsFrom code597 vertices597 edges597).toList == adj597.toList) = true :=
  Eq.refl true

private theorem adjChecked597 :
    (letI := codeOrder code597; indexedPredecessors code597.graph) = adj597 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code597 vertices597 increasingRaw597,
    beq_iff_eq.mp edgesRaw597]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw597)

private theorem strict597 :
    4 * codeD code597 < (Fintype.card code597.Vertex - 6) * codeC code597 :=
  MostafaFinal.strict_of_compact code597 adj597 witness597 scaled597 1
    adjChecked597.symm bfsRaw597 scoresRaw597 marginRaw597

private theorem decoded597 : decodeKey 4 [18, 288, 304, 548, 820] = some code597 := by
  have hserial : serialCode code597 = [18, 288, 304, 548, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code597 (by decide) (by decide +kernel)

private def code598 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[2, 0, 1, 3, 4].get⟩
private def adj598 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 7, 9], [6, 10, 13], [2, 5], [4, 8], [7, 9], [4, 8], [5, 11], [10, 12], [11, 13], [5, 12]]
private def witness598 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (5, 1), (6, 2), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1), (6, 2), (7, 2), (7, 2), (6, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (5, 1), (2, 1), (3, 1), (6, 1), (7, 2), (6, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (5, 1), (2, 1), (3, 1), (6, 1), (7, 2), (6, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled598 : Vector Nat 14 := #v[0, 24, 108, 44, 61, 74, 80, 11, 1, 11, 20, 2, 2, 20]
private def vertices598 : Vector code598.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code598.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code598.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code598.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code598.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code598.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code598.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code598.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code598.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code598.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code598.extra 4))⟩]
private def edges598 : List (code598.Vertex × code598.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code598.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code598.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code598.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code598.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code598.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code598.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code598.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code598.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code598.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code598.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code598.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code598.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code598.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code598.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code598.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code598.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code598.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code598.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code598.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code598.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw598 : bfsCheck 14 (adjData adj598) (witnessData witness598) = true :=
  Eq.refl true
private theorem scoresRaw598 : scoresCheck 14 2 (witnessData witness598) scaled598.toList = true :=
  Eq.refl true
private theorem marginRaw598 : marginCheck 14 (adjData adj598) scaled598.toList = true :=
  Eq.refl true
private theorem increasingRaw598 : increasing (vertices598.toList.map (vertexKey code598)) = true :=
  Eq.refl true
private theorem edgesRaw598 : ((orderedEdges code598) == edges598) = true :=
  Eq.refl true
private theorem adjRaw598 :
    ((predecessorsFrom code598 vertices598 edges598).toList == adj598.toList) = true :=
  Eq.refl true

private theorem adjChecked598 :
    (letI := codeOrder code598; indexedPredecessors code598.graph) = adj598 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code598 vertices598 increasingRaw598,
    beq_iff_eq.mp edgesRaw598]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw598)

private theorem strict598 :
    4 * codeD code598 < (Fintype.card code598.Vertex - 6) * codeC code598 :=
  MostafaFinal.strict_of_compact code598 adj598 witness598 scaled598 2
    adjChecked598.symm bfsRaw598 scoresRaw598 marginRaw598

private theorem decoded598 : decodeKey 4 [18, 288, 305, 547, 820] = some code598 := by
  have hserial : serialCode code598 = [18, 288, 305, 547, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code598 (by decide) (by decide +kernel)

private def code599 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[2, 0, 1, 4, 3].get⟩
private def adj599 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 7, 10], [6, 11, 13], [2, 5], [4, 8], [7, 9], [8, 10], [4, 9], [5, 12], [11, 13], [5, 12]]
private def witness599 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (6, 1), (7, 2), (6, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (5, 2), (2, 2), (3, 2), (6, 2), (7, 2), (7, 2), (6, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled599 : Vector Nat 14 := #v[0, 24, 110, 44, 74, 61, 72, 20, 2, 2, 20, 11, 1, 11]
private def vertices599 : Vector code599.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code599.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code599.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code599.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code599.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code599.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code599.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code599.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code599.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code599.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code599.extra 4))⟩]
private def edges599 : List (code599.Vertex × code599.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code599.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code599.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code599.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code599.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code599.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code599.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code599.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code599.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code599.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code599.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code599.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code599.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code599.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code599.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code599.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code599.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code599.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code599.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code599.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code599.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw599 : bfsCheck 14 (adjData adj599) (witnessData witness599) = true :=
  Eq.refl true
private theorem scoresRaw599 : scoresCheck 14 2 (witnessData witness599) scaled599.toList = true :=
  Eq.refl true
private theorem marginRaw599 : marginCheck 14 (adjData adj599) scaled599.toList = true :=
  Eq.refl true
private theorem increasingRaw599 : increasing (vertices599.toList.map (vertexKey code599)) = true :=
  Eq.refl true
private theorem edgesRaw599 : ((orderedEdges code599) == edges599) = true :=
  Eq.refl true
private theorem adjRaw599 :
    ((predecessorsFrom code599 vertices599 edges599).toList == adj599.toList) = true :=
  Eq.refl true

private theorem adjChecked599 :
    (letI := codeOrder code599; indexedPredecessors code599.graph) = adj599 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code599 vertices599 increasingRaw599,
    beq_iff_eq.mp edgesRaw599]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw599)

private theorem strict599 :
    4 * codeD code599 < (Fintype.card code599.Vertex - 6) * codeC code599 :=
  MostafaFinal.strict_of_compact code599 adj599 witness599 scaled599 2
    adjChecked599.symm bfsRaw599 scoresRaw599 marginRaw599

private theorem decoded599 : decodeKey 4 [18, 288, 305, 548, 819] = some code599 := by
  have hserial : serialCode code599 = [18, 288, 305, 548, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code599 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [17, 289, 306, 547, 819],
  [18, 288, 304, 547, 821],
  [18, 288, 304, 548, 820],
  [18, 288, 305, 547, 820],
  [18, 288, 305, 548, 819]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code595, code596, code597, code598, code599] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded595, decoded596, decoded597, decoded598, decoded599]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict595
  · exact strict596
  · exact strict597
  · exact strict598
  · exact strict599

end ScoreK4From0595To0600
