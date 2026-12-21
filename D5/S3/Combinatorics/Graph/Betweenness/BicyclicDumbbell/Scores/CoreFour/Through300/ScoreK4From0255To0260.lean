/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0255To0260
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

namespace ScoreK4From0255To0260

private def code255 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 1, 0, 7].get⟩
private def adj255 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 4, 6], [4, 5, 6], [2, 3], [3, 7, 13], [2, 3], [5, 8], [7, 9], [8, 10], [9, 11], [10, 12], [11, 13], [5, 12]]
private def witness255 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 2), (3, 1), (5, 2), (3, 1), (6, 2), (7, 2), (8, 2), (9, 4), (8, 2), (7, 2), (6, 2)], #v[(1, 1), (0, 1), (1, 1), (3, 2), (2, 1), (4, 2), (2, 1), (5, 2), (6, 2), (7, 2), (8, 4), (7, 2), (6, 2), (5, 2)], #v[(2, 1), (1, 1), (0, 1), (2, 2), (1, 1), (3, 2), (1, 1), (4, 2), (5, 2), (6, 2), (7, 4), (6, 2), (5, 2), (4, 2)], #v[(4, 2), (3, 2), (2, 2), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 2), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (2, 1), (0, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(7, 2), (6, 2), (5, 2), (3, 1), (4, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(8, 2), (7, 2), (6, 2), (4, 1), (5, 1), (3, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(9, 4), (8, 4), (7, 4), (5, 2), (6, 2), (4, 2), (6, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(8, 2), (7, 2), (6, 2), (4, 1), (5, 1), (3, 1), (5, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 2), (6, 2), (5, 2), (3, 1), (4, 1), (2, 1), (4, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled255 : Vector Nat 14 := #v[0, 48, 90, 162, 54, 186, 54, 78, 54, 30, 18, 30, 54, 78]
private def vertices255 : Vector code255.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code255.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code255.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code255.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code255.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code255.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code255.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code255.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code255.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code255.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code255.extra 4))⟩]
private def edges255 : List (code255.Vertex × code255.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code255.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code255.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code255.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code255.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code255.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code255.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code255.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code255.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code255.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code255.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code255.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code255.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code255.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code255.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code255.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code255.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code255.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code255.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code255.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code255.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw255 : bfsCheck 14 (adjData adj255) (witnessData witness255) = true :=
  Eq.refl true
private theorem scoresRaw255 : scoresCheck 14 4 (witnessData witness255) scaled255.toList = true :=
  Eq.refl true
private theorem marginRaw255 : marginCheck 14 (adjData adj255) scaled255.toList = true :=
  Eq.refl true
private theorem increasingRaw255 : increasing (vertices255.toList.map (vertexKey code255)) = true :=
  Eq.refl true
private theorem edgesRaw255 : ((orderedEdges code255) == edges255) = true :=
  Eq.refl true
private theorem adjRaw255 :
    ((predecessorsFrom code255 vertices255 edges255).toList == adj255.toList) = true :=
  Eq.refl true

private theorem adjChecked255 :
    (letI := codeOrder code255; indexedPredecessors code255.graph) = adj255 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code255 vertices255 increasingRaw255,
    beq_iff_eq.mp edgesRaw255]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw255)

private theorem strict255 :
    4 * codeD code255 < (Fintype.card code255.Vertex - 6) * codeC code255 :=
  MostafaFinal.strict_of_compact code255 adj255 witness255 scaled255 4
    adjChecked255.symm bfsRaw255 scoresRaw255 marginRaw255

private theorem decoded255 : decodeKey 4 [17, 289, 289, 560, 823] = some code255 := by
  have hserial : serialCode code255 = [17, 289, 289, 560, 823] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code255 (by decide) (by decide +kernel)

private def code256 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 1, 1, 6].get⟩
private def adj256 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 4, 6], [4, 6, 7], [2, 3], [7, 8, 13], [2, 3], [3, 5], [5, 9], [8, 10], [9, 11], [10, 12], [11, 13], [5, 12]]
private def witness256 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 2), (3, 1), (6, 2), (3, 1), (5, 2), (7, 2), (8, 2), (9, 2), (9, 2), (8, 2), (7, 2)], #v[(1, 1), (0, 1), (1, 1), (3, 2), (2, 1), (5, 2), (2, 1), (4, 2), (6, 2), (7, 2), (8, 2), (8, 2), (7, 2), (6, 2)], #v[(2, 1), (1, 1), (0, 1), (2, 2), (1, 1), (4, 2), (1, 1), (3, 2), (5, 2), (6, 2), (7, 2), (7, 2), (6, 2), (5, 2)], #v[(4, 2), (3, 2), (2, 2), (0, 1), (1, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 2), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (0, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (3, 1), (0, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(7, 2), (6, 2), (5, 2), (3, 1), (4, 1), (1, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(8, 2), (7, 2), (6, 2), (4, 1), (5, 1), (2, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(9, 2), (8, 2), (7, 2), (5, 1), (6, 1), (3, 1), (6, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(9, 2), (8, 2), (7, 2), (5, 1), (6, 1), (3, 1), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 2), (7, 2), (6, 2), (4, 1), (5, 1), (2, 1), (5, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (5, 2), (3, 1), (4, 1), (1, 1), (4, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled256 : Vector Nat 14 := #v[0, 24, 45, 81, 27, 90, 27, 84, 34, 20, 6, 6, 20, 34]
private def vertices256 : Vector code256.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code256.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code256.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code256.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code256.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code256.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code256.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code256.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code256.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code256.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code256.extra 4))⟩]
private def edges256 : List (code256.Vertex × code256.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code256.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code256.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code256.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code256.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code256.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code256.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code256.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code256.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code256.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code256.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code256.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code256.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code256.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code256.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code256.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code256.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code256.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code256.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code256.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code256.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw256 : bfsCheck 14 (adjData adj256) (witnessData witness256) = true :=
  Eq.refl true
private theorem scoresRaw256 : scoresCheck 14 2 (witnessData witness256) scaled256.toList = true :=
  Eq.refl true
private theorem marginRaw256 : marginCheck 14 (adjData adj256) scaled256.toList = true :=
  Eq.refl true
private theorem increasingRaw256 : increasing (vertices256.toList.map (vertexKey code256)) = true :=
  Eq.refl true
private theorem edgesRaw256 : ((orderedEdges code256) == edges256) = true :=
  Eq.refl true
private theorem adjRaw256 :
    ((predecessorsFrom code256 vertices256 edges256).toList == adj256.toList) = true :=
  Eq.refl true

private theorem adjChecked256 :
    (letI := codeOrder code256; indexedPredecessors code256.graph) = adj256 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code256 vertices256 increasingRaw256,
    beq_iff_eq.mp edgesRaw256]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw256)

private theorem strict256 :
    4 * codeD code256 < (Fintype.card code256.Vertex - 6) * codeC code256 :=
  MostafaFinal.strict_of_compact code256 adj256 witness256 scaled256 2
    adjChecked256.symm bfsRaw256 scoresRaw256 marginRaw256

private theorem decoded256 : decodeKey 4 [17, 289, 289, 561, 822] = some code256 := by
  have hserial : serialCode code256 = [17, 289, 289, 561, 822] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code256 (by decide) (by decide +kernel)

private def code257 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 1, 2, 5].get⟩
private def adj257 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 4, 6], [4, 6, 7], [2, 3], [8, 9, 13], [2, 3], [3, 8], [5, 7], [5, 10], [9, 11], [10, 12], [11, 13], [5, 12]]
private def witness257 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 2), (3, 1), (7, 2), (3, 1), (5, 2), (6, 2), (8, 2), (9, 2), (10, 4), (9, 2), (8, 2)], #v[(1, 1), (0, 1), (1, 1), (3, 2), (2, 1), (6, 2), (2, 1), (4, 2), (5, 2), (7, 2), (8, 2), (9, 4), (8, 2), (7, 2)], #v[(2, 1), (1, 1), (0, 1), (2, 2), (1, 1), (5, 2), (1, 1), (3, 2), (4, 2), (6, 2), (7, 2), (8, 4), (7, 2), (6, 2)], #v[(4, 2), (3, 2), (2, 2), (0, 1), (1, 1), (3, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 2), (2, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(7, 2), (6, 2), (5, 2), (3, 1), (4, 1), (0, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (4, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(8, 2), (7, 2), (6, 2), (4, 1), (5, 1), (1, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(9, 2), (8, 2), (7, 2), (5, 1), (6, 1), (2, 1), (6, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(10, 4), (9, 4), (8, 4), (6, 2), (7, 2), (3, 2), (7, 2), (5, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 2), (8, 2), (7, 2), (5, 1), (6, 1), (2, 1), (6, 1), (4, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 2), (7, 2), (6, 2), (4, 1), (5, 1), (1, 1), (5, 1), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled257 : Vector Nat 14 := #v[0, 48, 90, 162, 54, 168, 54, 168, 168, 56, 24, 8, 24, 56]
private def vertices257 : Vector code257.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code257.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code257.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code257.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code257.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code257.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code257.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code257.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code257.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code257.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code257.extra 4))⟩]
private def edges257 : List (code257.Vertex × code257.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code257.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code257.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code257.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code257.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code257.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code257.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code257.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code257.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code257.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code257.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code257.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code257.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code257.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code257.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code257.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code257.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code257.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code257.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code257.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code257.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw257 : bfsCheck 14 (adjData adj257) (witnessData witness257) = true :=
  Eq.refl true
private theorem scoresRaw257 : scoresCheck 14 4 (witnessData witness257) scaled257.toList = true :=
  Eq.refl true
private theorem marginRaw257 : marginCheck 14 (adjData adj257) scaled257.toList = true :=
  Eq.refl true
private theorem increasingRaw257 : increasing (vertices257.toList.map (vertexKey code257)) = true :=
  Eq.refl true
private theorem edgesRaw257 : ((orderedEdges code257) == edges257) = true :=
  Eq.refl true
private theorem adjRaw257 :
    ((predecessorsFrom code257 vertices257 edges257).toList == adj257.toList) = true :=
  Eq.refl true

private theorem adjChecked257 :
    (letI := codeOrder code257; indexedPredecessors code257.graph) = adj257 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code257 vertices257 increasingRaw257,
    beq_iff_eq.mp edgesRaw257]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw257)

private theorem strict257 :
    4 * codeD code257 < (Fintype.card code257.Vertex - 6) * codeC code257 :=
  MostafaFinal.strict_of_compact code257 adj257 witness257 scaled257 4
    adjChecked257.symm bfsRaw257 scoresRaw257 marginRaw257

private theorem decoded257 : decodeKey 4 [17, 289, 289, 562, 821] = some code257 := by
  have hserial : serialCode code257 = [17, 289, 289, 562, 821] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code257 (by decide) (by decide +kernel)

private def code258 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 1, 3, 4].get⟩
private def adj258 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 4, 6], [4, 6, 7], [2, 3], [9, 10, 13], [2, 3], [3, 8], [7, 9], [5, 8], [5, 11], [10, 12], [11, 13], [5, 12]]
private def witness258 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 2), (3, 1), (8, 2), (3, 1), (5, 2), (6, 2), (7, 2), (9, 2), (10, 2), (10, 2), (9, 2)], #v[(1, 1), (0, 1), (1, 1), (3, 2), (2, 1), (7, 2), (2, 1), (4, 2), (5, 2), (6, 2), (8, 2), (9, 2), (9, 2), (8, 2)], #v[(2, 1), (1, 1), (0, 1), (2, 2), (1, 1), (6, 2), (1, 1), (3, 2), (4, 2), (5, 2), (7, 2), (8, 2), (8, 2), (7, 2)], #v[(4, 2), (3, 2), (2, 2), (0, 1), (1, 1), (4, 1), (1, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (5, 1), (2, 2), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(8, 2), (7, 2), (6, 2), (4, 1), (5, 1), (0, 1), (5, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (5, 1), (0, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(7, 2), (6, 2), (5, 2), (3, 1), (4, 1), (1, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(9, 2), (8, 2), (7, 2), (5, 1), (6, 1), (1, 1), (6, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(10, 2), (9, 2), (8, 2), (6, 1), (7, 1), (2, 1), (7, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(10, 2), (9, 2), (8, 2), (6, 1), (7, 1), (2, 1), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(9, 2), (8, 2), (7, 2), (5, 1), (6, 1), (1, 1), (6, 1), (4, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled258 : Vector Nat 14 := #v[0, 24, 45, 81, 27, 74, 27, 84, 84, 80, 20, 2, 2, 20]
private def vertices258 : Vector code258.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code258.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code258.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code258.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code258.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code258.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code258.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code258.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code258.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code258.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code258.extra 4))⟩]
private def edges258 : List (code258.Vertex × code258.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code258.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code258.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code258.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code258.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code258.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code258.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code258.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code258.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code258.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code258.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code258.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code258.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code258.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code258.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code258.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code258.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code258.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code258.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code258.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code258.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw258 : bfsCheck 14 (adjData adj258) (witnessData witness258) = true :=
  Eq.refl true
private theorem scoresRaw258 : scoresCheck 14 2 (witnessData witness258) scaled258.toList = true :=
  Eq.refl true
private theorem marginRaw258 : marginCheck 14 (adjData adj258) scaled258.toList = true :=
  Eq.refl true
private theorem increasingRaw258 : increasing (vertices258.toList.map (vertexKey code258)) = true :=
  Eq.refl true
private theorem edgesRaw258 : ((orderedEdges code258) == edges258) = true :=
  Eq.refl true
private theorem adjRaw258 :
    ((predecessorsFrom code258 vertices258 edges258).toList == adj258.toList) = true :=
  Eq.refl true

private theorem adjChecked258 :
    (letI := codeOrder code258; indexedPredecessors code258.graph) = adj258 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code258 vertices258 increasingRaw258,
    beq_iff_eq.mp edgesRaw258]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw258)

private theorem strict258 :
    4 * codeD code258 < (Fintype.card code258.Vertex - 6) * codeC code258 :=
  MostafaFinal.strict_of_compact code258 adj258 witness258 scaled258 2
    adjChecked258.symm bfsRaw258 scoresRaw258 marginRaw258

private theorem decoded258 : decodeKey 4 [17, 289, 289, 563, 820] = some code258 := by
  have hserial : serialCode code258 = [17, 289, 289, 563, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code258 (by decide) (by decide +kernel)

private def code259 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 1, 4, 3].get⟩
private def adj259 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 4, 6], [4, 6, 7], [2, 3], [10, 11, 13], [2, 3], [3, 8], [7, 9], [8, 10], [5, 9], [5, 12], [11, 13], [5, 12]]
private def witness259 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 2), (3, 1), (9, 2), (3, 1), (5, 2), (6, 2), (7, 2), (8, 2), (10, 2), (11, 4), (10, 2)], #v[(1, 1), (0, 1), (1, 1), (3, 2), (2, 1), (8, 2), (2, 1), (4, 2), (5, 2), (6, 2), (7, 2), (9, 2), (10, 4), (9, 2)], #v[(2, 1), (1, 1), (0, 1), (2, 2), (1, 1), (7, 2), (1, 1), (3, 2), (4, 2), (5, 2), (6, 2), (8, 2), (9, 4), (8, 2)], #v[(4, 2), (3, 2), (2, 2), (0, 1), (1, 1), (5, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (6, 1), (2, 2), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(9, 2), (8, 2), (7, 2), (5, 1), (6, 1), (0, 1), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (6, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (2, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(7, 2), (6, 2), (5, 2), (3, 1), (4, 1), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(8, 2), (7, 2), (6, 2), (4, 1), (5, 1), (1, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(10, 2), (9, 2), (8, 2), (6, 1), (7, 1), (1, 1), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(11, 4), (10, 4), (9, 4), (7, 2), (8, 2), (2, 2), (8, 2), (6, 2), (5, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(10, 2), (9, 2), (8, 2), (6, 1), (7, 1), (1, 1), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled259 : Vector Nat 14 := #v[0, 48, 90, 162, 54, 122, 54, 168, 168, 160, 144, 22, 2, 22]
private def vertices259 : Vector code259.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code259.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code259.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code259.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code259.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code259.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code259.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code259.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code259.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code259.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code259.extra 4))⟩]
private def edges259 : List (code259.Vertex × code259.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code259.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code259.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code259.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code259.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code259.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code259.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code259.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code259.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code259.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code259.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code259.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code259.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code259.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code259.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code259.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code259.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code259.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code259.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code259.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code259.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw259 : bfsCheck 14 (adjData adj259) (witnessData witness259) = true :=
  Eq.refl true
private theorem scoresRaw259 : scoresCheck 14 4 (witnessData witness259) scaled259.toList = true :=
  Eq.refl true
private theorem marginRaw259 : marginCheck 14 (adjData adj259) scaled259.toList = true :=
  Eq.refl true
private theorem increasingRaw259 : increasing (vertices259.toList.map (vertexKey code259)) = true :=
  Eq.refl true
private theorem edgesRaw259 : ((orderedEdges code259) == edges259) = true :=
  Eq.refl true
private theorem adjRaw259 :
    ((predecessorsFrom code259 vertices259 edges259).toList == adj259.toList) = true :=
  Eq.refl true

private theorem adjChecked259 :
    (letI := codeOrder code259; indexedPredecessors code259.graph) = adj259 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code259 vertices259 increasingRaw259,
    beq_iff_eq.mp edgesRaw259]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw259)

private theorem strict259 :
    4 * codeD code259 < (Fintype.card code259.Vertex - 6) * codeC code259 :=
  MostafaFinal.strict_of_compact code259 adj259 witness259 scaled259 4
    adjChecked259.symm bfsRaw259 scoresRaw259 marginRaw259

private theorem decoded259 : decodeKey 4 [17, 289, 289, 564, 819] = some code259 := by
  have hserial : serialCode code259 = [17, 289, 289, 564, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code259 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [17, 289, 289, 560, 823],
  [17, 289, 289, 561, 822],
  [17, 289, 289, 562, 821],
  [17, 289, 289, 563, 820],
  [17, 289, 289, 564, 819]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code255, code256, code257, code258, code259] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded255, decoded256, decoded257, decoded258, decoded259]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict255
  · exact strict256
  · exact strict257
  · exact strict258
  · exact strict259

end ScoreK4From0255To0260
