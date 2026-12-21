/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through600/ScoreK4From0500To0505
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

namespace ScoreK4From0500To0505

private def code500 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[3, 0, 5, 0, 3].get⟩
private def adj500 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 5, 11], [4, 12, 14], [2, 3], [2, 8], [7, 9], [8, 10], [9, 11], [4, 10], [5, 13], [12, 14], [5, 13]]
private def witness500 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (6, 1), (3, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (5, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (0, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (3, 1), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (1, 1), (4, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (3, 2), (2, 2), (5, 2), (5, 2), (6, 2), (6, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (1, 1), (4, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled500 : Vector Nat 15 := #v[0, 26, 102, 48, 102, 67, 66, 30, 14, 6, 14, 30, 12, 1, 12]
private def vertices500 : Vector code500.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code500.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code500.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code500.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code500.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code500.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code500.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code500.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code500.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code500.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code500.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code500.extra 4))⟩]
private def edges500 : List (code500.Vertex × code500.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code500.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code500.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code500.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code500.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code500.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code500.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code500.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code500.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code500.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code500.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code500.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code500.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code500.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code500.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code500.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code500.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code500.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code500.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code500.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code500.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code500.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code500.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw500 : bfsCheck 15 (adjData adj500) (witnessData witness500) = true :=
  Eq.refl true
private theorem scoresRaw500 : scoresCheck 15 2 (witnessData witness500) scaled500.toList = true :=
  Eq.refl true
private theorem marginRaw500 : marginCheck 15 (adjData adj500) scaled500.toList = true :=
  Eq.refl true
private theorem increasingRaw500 : increasing (vertices500.toList.map (vertexKey code500)) = true :=
  Eq.refl true
private theorem edgesRaw500 : ((orderedEdges code500) == edges500) = true :=
  Eq.refl true
private theorem adjRaw500 :
    ((predecessorsFrom code500 vertices500 edges500).toList == adj500.toList) = true :=
  Eq.refl true

private theorem adjChecked500 :
    (letI := codeOrder code500; indexedPredecessors code500.graph) = adj500 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code500 vertices500 increasingRaw500,
    beq_iff_eq.mp edgesRaw500]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw500)

private theorem strict500 :
    4 * codeD code500 < (Fintype.card code500.Vertex - 6) * codeC code500 :=
  MostafaFinal.strict_of_compact code500 adj500 witness500 scaled500 2
    adjChecked500.symm bfsRaw500 scoresRaw500 marginRaw500

private theorem decoded500 : decodeKey 4 [19, 288, 293, 560, 819] = some code500 := by
  have hserial : serialCode code500 = [19, 288, 293, 560, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code500 (by decide) (by decide +kernel)

private def code501 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[3, 1, 1, 0, 6].get⟩
private def adj501 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [5, 7, 8], [1, 7], [5, 6, 8], [2, 4], [4, 9, 14], [2, 3], [2, 4], [6, 10], [9, 11], [10, 12], [11, 13], [12, 14], [6, 13]]
private def witness501 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 2), (5, 1), (7, 2), (3, 1), (5, 1), (8, 2), (9, 2), (10, 2), (10, 2), (9, 2), (8, 2)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 2), (4, 1), (6, 2), (2, 1), (4, 1), (7, 2), (8, 2), (9, 2), (9, 2), (8, 2), (7, 2)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 2), (1, 1), (3, 2), (1, 1), (1, 1), (4, 2), (5, 2), (6, 2), (6, 2), (5, 2), (4, 2)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 2), (3, 1), (5, 2), (1, 1), (3, 1), (6, 2), (7, 2), (8, 2), (8, 2), (7, 2), (6, 2)], #v[(6, 2), (5, 2), (2, 2), (4, 2), (0, 1), (1, 1), (1, 1), (3, 2), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 2), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (1, 1), (2, 1), (0, 1), (4, 2), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (4, 2), (0, 1), (2, 1), (5, 2), (6, 2), (7, 2), (7, 2), (6, 2), (5, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 2), (2, 1), (2, 1), (0, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (2, 1), (3, 1), (1, 1), (5, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(9, 2), (8, 2), (5, 2), (7, 2), (3, 1), (4, 1), (2, 1), (6, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(10, 2), (9, 2), (6, 2), (8, 2), (4, 1), (5, 1), (3, 1), (7, 2), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(10, 2), (9, 2), (6, 2), (8, 2), (4, 1), (5, 1), (3, 1), (7, 2), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 2), (8, 2), (5, 2), (7, 2), (3, 1), (4, 1), (2, 1), (6, 2), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (2, 1), (3, 1), (1, 1), (5, 2), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled501 : Vector Nat 15 := #v[0, 26, 81, 48, 99, 40, 102, 66, 40, 38, 22, 6, 6, 22, 38]
private def vertices501 : Vector code501.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code501.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code501.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code501.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code501.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code501.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code501.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code501.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code501.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code501.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code501.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code501.extra 4))⟩]
private def edges501 : List (code501.Vertex × code501.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code501.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code501.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code501.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code501.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code501.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code501.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code501.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code501.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code501.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code501.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code501.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code501.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code501.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code501.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code501.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code501.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code501.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code501.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code501.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code501.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code501.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code501.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw501 : bfsCheck 15 (adjData adj501) (witnessData witness501) = true :=
  Eq.refl true
private theorem scoresRaw501 : scoresCheck 15 2 (witnessData witness501) scaled501.toList = true :=
  Eq.refl true
private theorem marginRaw501 : marginCheck 15 (adjData adj501) scaled501.toList = true :=
  Eq.refl true
private theorem increasingRaw501 : increasing (vertices501.toList.map (vertexKey code501)) = true :=
  Eq.refl true
private theorem edgesRaw501 : ((orderedEdges code501) == edges501) = true :=
  Eq.refl true
private theorem adjRaw501 :
    ((predecessorsFrom code501 vertices501 edges501).toList == adj501.toList) = true :=
  Eq.refl true

private theorem adjChecked501 :
    (letI := codeOrder code501; indexedPredecessors code501.graph) = adj501 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code501 vertices501 increasingRaw501,
    beq_iff_eq.mp edgesRaw501]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw501)

private theorem strict501 :
    4 * codeD code501 < (Fintype.card code501.Vertex - 6) * codeC code501 :=
  MostafaFinal.strict_of_compact code501 adj501 witness501 scaled501 2
    adjChecked501.symm bfsRaw501 scoresRaw501 marginRaw501

private theorem decoded501 : decodeKey 4 [19, 289, 289, 560, 822] = some code501 := by
  have hserial : serialCode code501 = [19, 289, 289, 560, 822] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code501 (by decide) (by decide +kernel)

private def code502 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[3, 1, 1, 1, 5].get⟩
private def adj502 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [5, 7, 8], [1, 7], [5, 8, 9], [2, 4], [9, 10, 14], [2, 3], [2, 4], [4, 6], [6, 11], [10, 12], [11, 13], [12, 14], [6, 13]]
private def witness502 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 2), (5, 1), (8, 2), (3, 1), (5, 1), (7, 2), (9, 2), (10, 2), (11, 4), (10, 2), (9, 2)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 2), (4, 1), (7, 2), (2, 1), (4, 1), (6, 2), (8, 2), (9, 2), (10, 4), (9, 2), (8, 2)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 2), (1, 1), (4, 2), (1, 1), (1, 1), (3, 2), (5, 2), (6, 2), (7, 4), (6, 2), (5, 2)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 2), (3, 1), (6, 2), (1, 1), (3, 1), (5, 2), (7, 2), (8, 2), (9, 4), (8, 2), (7, 2)], #v[(6, 2), (5, 2), (2, 2), (4, 2), (0, 1), (1, 1), (2, 1), (3, 2), (1, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 2), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (2, 1), (3, 1), (0, 1), (5, 2), (3, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (5, 2), (0, 1), (2, 1), (4, 2), (6, 2), (7, 2), (8, 4), (7, 2), (6, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 2), (3, 1), (2, 1), (0, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (1, 1), (2, 1), (1, 1), (4, 2), (2, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(9, 2), (8, 2), (5, 2), (7, 2), (3, 1), (4, 1), (1, 1), (6, 2), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(10, 2), (9, 2), (6, 2), (8, 2), (4, 1), (5, 1), (2, 1), (7, 2), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(11, 4), (10, 4), (7, 4), (9, 4), (5, 2), (6, 2), (3, 2), (8, 4), (6, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(10, 2), (9, 2), (6, 2), (8, 2), (4, 1), (5, 1), (2, 1), (7, 2), (5, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(9, 2), (8, 2), (5, 2), (7, 2), (3, 1), (4, 1), (1, 1), (6, 2), (4, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled502 : Vector Nat 15 := #v[0, 52, 162, 96, 198, 80, 188, 132, 80, 192, 62, 26, 8, 26, 62]
private def vertices502 : Vector code502.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code502.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code502.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code502.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code502.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code502.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code502.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code502.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code502.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code502.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code502.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code502.extra 4))⟩]
private def edges502 : List (code502.Vertex × code502.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code502.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code502.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code502.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code502.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code502.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code502.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code502.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code502.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code502.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code502.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code502.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code502.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code502.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code502.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code502.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code502.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code502.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code502.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code502.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code502.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code502.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code502.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw502 : bfsCheck 15 (adjData adj502) (witnessData witness502) = true :=
  Eq.refl true
private theorem scoresRaw502 : scoresCheck 15 4 (witnessData witness502) scaled502.toList = true :=
  Eq.refl true
private theorem marginRaw502 : marginCheck 15 (adjData adj502) scaled502.toList = true :=
  Eq.refl true
private theorem increasingRaw502 : increasing (vertices502.toList.map (vertexKey code502)) = true :=
  Eq.refl true
private theorem edgesRaw502 : ((orderedEdges code502) == edges502) = true :=
  Eq.refl true
private theorem adjRaw502 :
    ((predecessorsFrom code502 vertices502 edges502).toList == adj502.toList) = true :=
  Eq.refl true

private theorem adjChecked502 :
    (letI := codeOrder code502; indexedPredecessors code502.graph) = adj502 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code502 vertices502 increasingRaw502,
    beq_iff_eq.mp edgesRaw502]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw502)

private theorem strict502 :
    4 * codeD code502 < (Fintype.card code502.Vertex - 6) * codeC code502 :=
  MostafaFinal.strict_of_compact code502 adj502 witness502 scaled502 4
    adjChecked502.symm bfsRaw502 scoresRaw502 marginRaw502

private theorem decoded502 : decodeKey 4 [19, 289, 289, 561, 821] = some code502 := by
  have hserial : serialCode code502 = [19, 289, 289, 561, 821] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code502 (by decide) (by decide +kernel)

private def code503 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[3, 1, 1, 2, 4].get⟩
private def adj503 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [5, 7, 8], [1, 7], [5, 8, 9], [2, 4], [10, 11, 14], [2, 3], [2, 4], [4, 10], [6, 9], [6, 12], [11, 13], [12, 14], [6, 13]]
private def witness503 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 2), (5, 1), (9, 2), (3, 1), (5, 1), (7, 2), (8, 2), (10, 2), (11, 2), (11, 2), (10, 2)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 2), (4, 1), (8, 2), (2, 1), (4, 1), (6, 2), (7, 2), (9, 2), (10, 2), (10, 2), (9, 2)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 2), (1, 1), (5, 2), (1, 1), (1, 1), (3, 2), (4, 2), (6, 2), (7, 2), (7, 2), (6, 2)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 2), (3, 1), (7, 2), (1, 1), (3, 1), (5, 2), (6, 2), (8, 2), (9, 2), (9, 2), (8, 2)], #v[(6, 2), (5, 2), (2, 2), (4, 2), (0, 1), (1, 1), (3, 1), (3, 2), (1, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (4, 1), (2, 1), (2, 2), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(9, 2), (8, 2), (5, 2), (7, 2), (3, 1), (4, 1), (0, 1), (6, 2), (4, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (6, 2), (0, 1), (2, 1), (4, 2), (5, 2), (7, 2), (8, 2), (8, 2), (7, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 2), (4, 1), (2, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (1, 1), (2, 1), (2, 1), (4, 2), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (2, 1), (3, 1), (1, 1), (5, 2), (3, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(10, 2), (9, 2), (6, 2), (8, 2), (4, 1), (5, 1), (1, 1), (7, 2), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(11, 2), (10, 2), (7, 2), (9, 2), (5, 1), (6, 1), (2, 1), (8, 2), (6, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(11, 2), (10, 2), (7, 2), (9, 2), (5, 1), (6, 1), (2, 1), (8, 2), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(10, 2), (9, 2), (6, 2), (8, 2), (4, 1), (5, 1), (1, 1), (7, 2), (5, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled503 : Vector Nat 15 := #v[0, 26, 81, 48, 99, 40, 82, 66, 40, 96, 90, 22, 2, 2, 22]
private def vertices503 : Vector code503.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code503.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code503.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code503.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code503.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code503.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code503.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code503.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code503.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code503.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code503.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code503.extra 4))⟩]
private def edges503 : List (code503.Vertex × code503.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code503.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code503.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code503.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code503.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code503.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code503.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code503.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code503.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code503.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code503.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code503.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code503.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code503.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code503.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code503.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code503.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code503.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code503.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code503.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code503.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code503.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code503.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw503 : bfsCheck 15 (adjData adj503) (witnessData witness503) = true :=
  Eq.refl true
private theorem scoresRaw503 : scoresCheck 15 2 (witnessData witness503) scaled503.toList = true :=
  Eq.refl true
private theorem marginRaw503 : marginCheck 15 (adjData adj503) scaled503.toList = true :=
  Eq.refl true
private theorem increasingRaw503 : increasing (vertices503.toList.map (vertexKey code503)) = true :=
  Eq.refl true
private theorem edgesRaw503 : ((orderedEdges code503) == edges503) = true :=
  Eq.refl true
private theorem adjRaw503 :
    ((predecessorsFrom code503 vertices503 edges503).toList == adj503.toList) = true :=
  Eq.refl true

private theorem adjChecked503 :
    (letI := codeOrder code503; indexedPredecessors code503.graph) = adj503 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code503 vertices503 increasingRaw503,
    beq_iff_eq.mp edgesRaw503]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw503)

private theorem strict503 :
    4 * codeD code503 < (Fintype.card code503.Vertex - 6) * codeC code503 :=
  MostafaFinal.strict_of_compact code503 adj503 witness503 scaled503 2
    adjChecked503.symm bfsRaw503 scoresRaw503 marginRaw503

private theorem decoded503 : decodeKey 4 [19, 289, 289, 562, 820] = some code503 := by
  have hserial : serialCode code503 = [19, 289, 289, 562, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code503 (by decide) (by decide +kernel)

private def code504 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[3, 1, 1, 3, 3].get⟩
private def adj504 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [5, 7, 8], [1, 7], [5, 8, 9], [2, 4], [11, 12, 14], [2, 3], [2, 4], [4, 10], [9, 11], [6, 10], [6, 13], [12, 14], [6, 13]]
private def witness504 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 2), (5, 1), (10, 2), (3, 1), (5, 1), (7, 2), (8, 2), (9, 2), (11, 2), (12, 4), (11, 2)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 2), (4, 1), (9, 2), (2, 1), (4, 1), (6, 2), (7, 2), (8, 2), (10, 2), (11, 4), (10, 2)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 2), (1, 1), (6, 2), (1, 1), (1, 1), (3, 2), (4, 2), (5, 2), (7, 2), (8, 4), (7, 2)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 2), (3, 1), (8, 2), (1, 1), (3, 1), (5, 2), (6, 2), (7, 2), (9, 2), (10, 4), (9, 2)], #v[(6, 2), (5, 2), (2, 2), (4, 2), (0, 1), (1, 1), (4, 1), (3, 2), (1, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (5, 1), (2, 1), (2, 2), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(10, 2), (9, 2), (6, 2), (8, 2), (4, 1), (5, 1), (0, 1), (7, 2), (5, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (7, 2), (0, 1), (2, 1), (4, 2), (5, 2), (6, 2), (8, 2), (9, 4), (8, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 2), (5, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (1, 1), (2, 1), (3, 1), (4, 2), (2, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (2, 1), (3, 1), (2, 1), (5, 2), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(9, 2), (8, 2), (5, 2), (7, 2), (3, 1), (4, 1), (1, 1), (6, 2), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(11, 2), (10, 2), (7, 2), (9, 2), (5, 1), (6, 1), (1, 1), (8, 2), (6, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(12, 4), (11, 4), (8, 4), (10, 4), (6, 2), (7, 2), (2, 2), (9, 4), (7, 2), (5, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(11, 2), (10, 2), (7, 2), (9, 2), (5, 1), (6, 1), (1, 1), (8, 2), (6, 1), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled504 : Vector Nat 15 := #v[0, 52, 162, 96, 198, 80, 134, 132, 80, 192, 180, 160, 24, 2, 24]
private def vertices504 : Vector code504.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code504.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code504.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code504.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code504.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code504.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code504.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code504.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code504.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code504.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code504.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code504.extra 4))⟩]
private def edges504 : List (code504.Vertex × code504.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code504.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code504.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code504.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code504.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code504.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code504.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code504.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code504.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code504.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code504.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code504.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code504.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code504.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code504.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code504.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code504.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code504.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code504.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code504.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code504.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code504.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code504.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw504 : bfsCheck 15 (adjData adj504) (witnessData witness504) = true :=
  Eq.refl true
private theorem scoresRaw504 : scoresCheck 15 4 (witnessData witness504) scaled504.toList = true :=
  Eq.refl true
private theorem marginRaw504 : marginCheck 15 (adjData adj504) scaled504.toList = true :=
  Eq.refl true
private theorem increasingRaw504 : increasing (vertices504.toList.map (vertexKey code504)) = true :=
  Eq.refl true
private theorem edgesRaw504 : ((orderedEdges code504) == edges504) = true :=
  Eq.refl true
private theorem adjRaw504 :
    ((predecessorsFrom code504 vertices504 edges504).toList == adj504.toList) = true :=
  Eq.refl true

private theorem adjChecked504 :
    (letI := codeOrder code504; indexedPredecessors code504.graph) = adj504 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code504 vertices504 increasingRaw504,
    beq_iff_eq.mp edgesRaw504]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw504)

private theorem strict504 :
    4 * codeD code504 < (Fintype.card code504.Vertex - 6) * codeC code504 :=
  MostafaFinal.strict_of_compact code504 adj504 witness504 scaled504 4
    adjChecked504.symm bfsRaw504 scoresRaw504 marginRaw504

private theorem decoded504 : decodeKey 4 [19, 289, 289, 563, 819] = some code504 := by
  have hserial : serialCode code504 = [19, 289, 289, 563, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code504 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [19, 288, 293, 560, 819],
  [19, 289, 289, 560, 822],
  [19, 289, 289, 561, 821],
  [19, 289, 289, 562, 820],
  [19, 289, 289, 563, 819]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code500, code501, code502, code503, code504] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded500, decoded501, decoded502, decoded503, decoded504]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict500
  · exact strict501
  · exact strict502
  · exact strict503
  · exact strict504

end ScoreK4From0500To0505
