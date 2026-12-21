/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through600/ScoreK4From0320To0325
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

namespace ScoreK4From0320To0325

private def code320 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[5, 1, 1, 0, 3].get⟩
private def adj320 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [5, 8, 10], [1, 7], [5, 6, 8], [2, 4], [4, 11, 13], [3, 9], [2, 4], [7, 10], [2, 9], [6, 12], [11, 13], [6, 12]]
private def witness320 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (8, 2), (7, 1), (9, 2), (3, 1), (7, 1), (4, 1), (5, 1), (10, 2), (11, 4), (10, 2)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (7, 2), (6, 1), (8, 2), (2, 1), (6, 1), (3, 1), (4, 1), (9, 2), (10, 4), (9, 2)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (2, 2), (1, 1), (3, 2), (3, 1), (1, 1), (2, 1), (1, 1), (4, 2), (5, 4), (4, 2)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (6, 2), (5, 1), (7, 2), (1, 1), (5, 1), (2, 1), (3, 1), (8, 2), (9, 4), (8, 2)], #v[(8, 2), (7, 2), (2, 2), (6, 2), (0, 1), (1, 1), (1, 1), (5, 2), (1, 1), (4, 2), (3, 2), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (1, 1), (0, 1), (2, 1), (4, 1), (2, 2), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(9, 2), (8, 2), (3, 2), (7, 2), (1, 1), (2, 1), (0, 1), (6, 2), (2, 1), (5, 2), (4, 2), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (5, 2), (4, 1), (6, 2), (0, 1), (4, 1), (1, 1), (2, 1), (7, 2), (8, 4), (7, 2)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (1, 1), (2, 2), (2, 1), (4, 1), (0, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (4, 2), (3, 1), (5, 2), (1, 1), (3, 1), (0, 1), (1, 1), (6, 2), (7, 4), (6, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (3, 2), (2, 1), (4, 2), (2, 1), (2, 1), (1, 1), (0, 1), (5, 2), (6, 4), (5, 2)], #v[(10, 2), (9, 2), (4, 2), (8, 2), (2, 1), (3, 1), (1, 1), (7, 2), (3, 1), (6, 2), (5, 2), (0, 1), (1, 1), (2, 2)], #v[(11, 4), (10, 4), (5, 4), (9, 4), (3, 2), (4, 2), (2, 2), (8, 4), (4, 2), (7, 4), (6, 4), (1, 1), (0, 1), (1, 1)], #v[(10, 2), (9, 2), (4, 2), (8, 2), (2, 1), (3, 1), (1, 1), (7, 2), (3, 1), (6, 2), (5, 2), (2, 2), (1, 1), (0, 1)]]
private def scaled320 : Vector Nat 14 := #v[0, 48, 170, 88, 146, 70, 122, 120, 70, 144, 160, 22, 2, 22]
private def vertices320 : Vector code320.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code320.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code320.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code320.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code320.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code320.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code320.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code320.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code320.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code320.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code320.extra 4))⟩]
private def edges320 : List (code320.Vertex × code320.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code320.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code320.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code320.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code320.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code320.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code320.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code320.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code320.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code320.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code320.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code320.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code320.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code320.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code320.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code320.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code320.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code320.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code320.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code320.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code320.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw320 : bfsCheck 14 (adjData adj320) (witnessData witness320) = true :=
  Eq.refl true
private theorem scoresRaw320 : scoresCheck 14 4 (witnessData witness320) scaled320.toList = true :=
  Eq.refl true
private theorem marginRaw320 : marginCheck 14 (adjData adj320) scaled320.toList = true :=
  Eq.refl true
private theorem increasingRaw320 : increasing (vertices320.toList.map (vertexKey code320)) = true :=
  Eq.refl true
private theorem edgesRaw320 : ((orderedEdges code320) == edges320) = true :=
  Eq.refl true
private theorem adjRaw320 :
    ((predecessorsFrom code320 vertices320 edges320).toList == adj320.toList) = true :=
  Eq.refl true

private theorem adjChecked320 :
    (letI := codeOrder code320; indexedPredecessors code320.graph) = adj320 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code320 vertices320 increasingRaw320,
    beq_iff_eq.mp edgesRaw320]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw320)

private theorem strict320 :
    4 * codeD code320 < (Fintype.card code320.Vertex - 6) * codeC code320 :=
  MostafaFinal.strict_of_compact code320 adj320 witness320 scaled320 4
    adjChecked320.symm bfsRaw320 scoresRaw320 marginRaw320

private theorem decoded320 : decodeKey 4 [21, 289, 289, 560, 819] = some code320 := by
  have hserial : serialCode code320 = [21, 289, 289, 560, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code320 (by decide) (by decide +kernel)

private def code321 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 2, 0, 9].get⟩
private def adj321 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2, 4], [1, 3, 5], [2, 6, 14], [1, 5], [2, 4], [3, 7], [6, 8], [7, 9], [8, 10], [9, 11], [10, 12], [11, 13], [12, 14], [3, 13]]
private def witness321 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 2), (4, 1), (5, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 2), (3, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 2), (3, 2), (0, 1), (1, 1), (4, 2), (5, 2), (6, 2), (7, 2), (8, 4), (7, 2), (6, 2), (5, 2), (4, 2)], #v[(3, 2), (2, 2), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (6, 2), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (7, 2), (6, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2)], #v[(8, 2), (7, 2), (6, 2), (5, 2), (8, 4), (7, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (7, 2), (6, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (6, 2), (5, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled321 : Vector Nat 15 := #v[0, 74, 164, 212, 4, 22, 102, 82, 62, 42, 32, 42, 62, 82, 102]
private def vertices321 : Vector code321.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code321.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code321.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code321.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code321.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code321.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code321.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code321.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code321.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code321.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code321.extra 4))⟩, Sum.inr ⟨4, (⟨8, by decide⟩ : Fin (code321.extra 4))⟩]
private def edges321 : List (code321.Vertex × code321.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code321.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code321.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code321.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code321.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code321.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code321.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code321.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code321.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code321.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code321.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code321.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code321.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code321.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code321.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code321.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code321.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code321.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code321.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code321.extra 4))⟩), (Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code321.extra 4))⟩, Sum.inr ⟨4, (⟨8, by decide⟩ : Fin (code321.extra 4))⟩), (Sum.inr ⟨4, (⟨8, by decide⟩ : Fin (code321.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw321 : bfsCheck 15 (adjData adj321) (witnessData witness321) = true :=
  Eq.refl true
private theorem scoresRaw321 : scoresCheck 15 4 (witnessData witness321) scaled321.toList = true :=
  Eq.refl true
private theorem marginRaw321 : marginCheck 15 (adjData adj321) scaled321.toList = true :=
  Eq.refl true
private theorem increasingRaw321 : increasing (vertices321.toList.map (vertexKey code321)) = true :=
  Eq.refl true
private theorem edgesRaw321 : ((orderedEdges code321) == edges321) = true :=
  Eq.refl true
private theorem adjRaw321 :
    ((predecessorsFrom code321 vertices321 edges321).toList == adj321.toList) = true :=
  Eq.refl true

private theorem adjChecked321 :
    (letI := codeOrder code321; indexedPredecessors code321.graph) = adj321 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code321 vertices321 increasingRaw321,
    beq_iff_eq.mp edgesRaw321]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw321)

private theorem strict321 :
    4 * codeD code321 < (Fintype.card code321.Vertex - 6) * codeC code321 :=
  MostafaFinal.strict_of_compact code321 adj321 witness321 scaled321 4
    adjChecked321.symm bfsRaw321 scoresRaw321 marginRaw321

private theorem decoded321 : decodeKey 4 [16, 288, 290, 560, 825] = some code321 := by
  have hserial : serialCode code321 = [16, 288, 290, 560, 825] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code321 (by decide) (by decide +kernel)

private def code322 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 2, 1, 8].get⟩
private def adj322 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2, 4], [1, 5, 6], [6, 7, 14], [1, 5], [2, 4], [2, 3], [3, 8], [7, 9], [8, 10], [9, 11], [10, 12], [11, 13], [12, 14], [3, 13]]
private def witness322 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 2), (3, 1), (5, 1), (6, 1), (7, 1), (8, 1), (8, 1), (7, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 2), (2, 1), (4, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (2, 2), (1, 1), (1, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (4, 2), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 2), (4, 2), (0, 1), (1, 1), (3, 2), (5, 2), (6, 2), (7, 2), (8, 2), (8, 2), (7, 2), (6, 2), (5, 2)], #v[(3, 2), (2, 2), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 2), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (6, 2), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (7, 2), (6, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(8, 1), (7, 1), (6, 1), (4, 1), (8, 2), (7, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(8, 1), (7, 1), (6, 1), (4, 1), (8, 2), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (7, 2), (6, 1), (4, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (6, 2), (5, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 2), (4, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled322 : Vector Nat 15 := #v[0, 37, 82, 108, 2, 11, 90, 48, 36, 24, 12, 12, 24, 36, 48]
private def vertices322 : Vector code322.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code322.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code322.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code322.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code322.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code322.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code322.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code322.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code322.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code322.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code322.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code322.extra 4))⟩]
private def edges322 : List (code322.Vertex × code322.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code322.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code322.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code322.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code322.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code322.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code322.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code322.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code322.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code322.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code322.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code322.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code322.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code322.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code322.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code322.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code322.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code322.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code322.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code322.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code322.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code322.extra 4))⟩), (Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code322.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw322 : bfsCheck 15 (adjData adj322) (witnessData witness322) = true :=
  Eq.refl true
private theorem scoresRaw322 : scoresCheck 15 2 (witnessData witness322) scaled322.toList = true :=
  Eq.refl true
private theorem marginRaw322 : marginCheck 15 (adjData adj322) scaled322.toList = true :=
  Eq.refl true
private theorem increasingRaw322 : increasing (vertices322.toList.map (vertexKey code322)) = true :=
  Eq.refl true
private theorem edgesRaw322 : ((orderedEdges code322) == edges322) = true :=
  Eq.refl true
private theorem adjRaw322 :
    ((predecessorsFrom code322 vertices322 edges322).toList == adj322.toList) = true :=
  Eq.refl true

private theorem adjChecked322 :
    (letI := codeOrder code322; indexedPredecessors code322.graph) = adj322 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code322 vertices322 increasingRaw322,
    beq_iff_eq.mp edgesRaw322]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw322)

private theorem strict322 :
    4 * codeD code322 < (Fintype.card code322.Vertex - 6) * codeC code322 :=
  MostafaFinal.strict_of_compact code322 adj322 witness322 scaled322 2
    adjChecked322.symm bfsRaw322 scoresRaw322 marginRaw322

private theorem decoded322 : decodeKey 4 [16, 288, 290, 561, 824] = some code322 := by
  have hserial : serialCode code322 = [16, 288, 290, 561, 824] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code322 (by decide) (by decide +kernel)

private def code323 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 2, 2, 7].get⟩
private def adj323 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2, 4], [1, 5, 6], [7, 8, 14], [1, 5], [2, 4], [2, 7], [3, 6], [3, 9], [8, 10], [9, 11], [10, 12], [11, 13], [12, 14], [3, 13]]
private def witness323 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (2, 1), (3, 2), (3, 1), (4, 1), (6, 1), (7, 1), (8, 1), (9, 2), (8, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (1, 1), (2, 2), (2, 1), (3, 1), (5, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (2, 2), (1, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (5, 2), (4, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 2), (5, 2), (0, 1), (1, 1), (3, 2), (4, 2), (6, 2), (7, 2), (8, 2), (9, 4), (8, 2), (7, 2), (6, 2)], #v[(3, 2), (2, 2), (1, 1), (4, 1), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (6, 2), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (2, 1), (7, 2), (6, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(8, 1), (7, 1), (6, 1), (3, 1), (8, 2), (7, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(9, 2), (8, 2), (7, 2), (4, 2), (9, 4), (8, 2), (6, 2), (5, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(8, 1), (7, 1), (6, 1), (3, 1), (8, 2), (7, 1), (5, 1), (4, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (2, 1), (7, 2), (6, 1), (4, 1), (3, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (6, 2), (5, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled323 : Vector Nat 15 := #v[0, 74, 164, 214, 4, 22, 180, 192, 88, 60, 32, 18, 32, 60, 88]
private def vertices323 : Vector code323.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code323.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code323.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code323.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code323.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code323.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code323.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code323.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code323.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code323.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code323.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code323.extra 4))⟩]
private def edges323 : List (code323.Vertex × code323.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code323.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code323.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code323.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code323.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code323.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code323.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code323.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code323.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code323.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code323.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code323.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code323.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code323.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code323.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code323.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code323.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code323.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code323.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code323.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code323.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code323.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code323.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw323 : bfsCheck 15 (adjData adj323) (witnessData witness323) = true :=
  Eq.refl true
private theorem scoresRaw323 : scoresCheck 15 4 (witnessData witness323) scaled323.toList = true :=
  Eq.refl true
private theorem marginRaw323 : marginCheck 15 (adjData adj323) scaled323.toList = true :=
  Eq.refl true
private theorem increasingRaw323 : increasing (vertices323.toList.map (vertexKey code323)) = true :=
  Eq.refl true
private theorem edgesRaw323 : ((orderedEdges code323) == edges323) = true :=
  Eq.refl true
private theorem adjRaw323 :
    ((predecessorsFrom code323 vertices323 edges323).toList == adj323.toList) = true :=
  Eq.refl true

private theorem adjChecked323 :
    (letI := codeOrder code323; indexedPredecessors code323.graph) = adj323 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code323 vertices323 increasingRaw323,
    beq_iff_eq.mp edgesRaw323]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw323)

private theorem strict323 :
    4 * codeD code323 < (Fintype.card code323.Vertex - 6) * codeC code323 :=
  MostafaFinal.strict_of_compact code323 adj323 witness323 scaled323 4
    adjChecked323.symm bfsRaw323 scoresRaw323 marginRaw323

private theorem decoded323 : decodeKey 4 [16, 288, 290, 562, 823] = some code323 := by
  have hserial : serialCode code323 = [16, 288, 290, 562, 823] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code323 (by decide) (by decide +kernel)

private def code324 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 2, 3, 6].get⟩
private def adj324 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2, 4], [1, 5, 6], [8, 9, 14], [1, 5], [2, 4], [2, 7], [6, 8], [3, 7], [3, 10], [9, 11], [10, 12], [11, 13], [12, 14], [3, 13]]
private def witness324 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (6, 1), (2, 1), (3, 2), (3, 1), (4, 1), (5, 1), (7, 1), (8, 1), (9, 1), (9, 1), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (1, 1), (5, 1), (1, 1), (2, 2), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (8, 1), (8, 1), (7, 1), (6, 1)], #v[(2, 1), (1, 1), (0, 1), (4, 1), (2, 2), (1, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(6, 1), (5, 1), (4, 1), (0, 1), (6, 2), (5, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 2), (6, 2), (0, 1), (1, 1), (3, 2), (4, 2), (5, 2), (7, 2), (8, 2), (9, 2), (9, 2), (8, 2), (7, 2)], #v[(3, 2), (2, 2), (1, 1), (5, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (8, 1), (8, 1), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (1, 1), (7, 2), (6, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (2, 1), (8, 2), (7, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(9, 1), (8, 1), (7, 1), (3, 1), (9, 2), (8, 1), (6, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(9, 1), (8, 1), (7, 1), (3, 1), (9, 2), (8, 1), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (2, 1), (8, 2), (7, 1), (5, 1), (4, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (5, 1), (1, 1), (7, 2), (6, 1), (4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled324 : Vector Nat 15 := #v[0, 37, 82, 102, 2, 11, 90, 96, 98, 38, 22, 6, 6, 22, 38]
private def vertices324 : Vector code324.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code324.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code324.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code324.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code324.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code324.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code324.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code324.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code324.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code324.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code324.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code324.extra 4))⟩]
private def edges324 : List (code324.Vertex × code324.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code324.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code324.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code324.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code324.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code324.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code324.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code324.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code324.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code324.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code324.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code324.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code324.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code324.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code324.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code324.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code324.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code324.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code324.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code324.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code324.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code324.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code324.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw324 : bfsCheck 15 (adjData adj324) (witnessData witness324) = true :=
  Eq.refl true
private theorem scoresRaw324 : scoresCheck 15 2 (witnessData witness324) scaled324.toList = true :=
  Eq.refl true
private theorem marginRaw324 : marginCheck 15 (adjData adj324) scaled324.toList = true :=
  Eq.refl true
private theorem increasingRaw324 : increasing (vertices324.toList.map (vertexKey code324)) = true :=
  Eq.refl true
private theorem edgesRaw324 : ((orderedEdges code324) == edges324) = true :=
  Eq.refl true
private theorem adjRaw324 :
    ((predecessorsFrom code324 vertices324 edges324).toList == adj324.toList) = true :=
  Eq.refl true

private theorem adjChecked324 :
    (letI := codeOrder code324; indexedPredecessors code324.graph) = adj324 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code324 vertices324 increasingRaw324,
    beq_iff_eq.mp edgesRaw324]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw324)

private theorem strict324 :
    4 * codeD code324 < (Fintype.card code324.Vertex - 6) * codeC code324 :=
  MostafaFinal.strict_of_compact code324 adj324 witness324 scaled324 2
    adjChecked324.symm bfsRaw324 scoresRaw324 marginRaw324

private theorem decoded324 : decodeKey 4 [16, 288, 290, 563, 822] = some code324 := by
  have hserial : serialCode code324 = [16, 288, 290, 563, 822] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code324 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [21, 289, 289, 560, 819],
  [16, 288, 290, 560, 825],
  [16, 288, 290, 561, 824],
  [16, 288, 290, 562, 823],
  [16, 288, 290, 563, 822]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code320, code321, code322, code323, code324] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded320, decoded321, decoded322, decoded323, decoded324]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict320
  · exact strict321
  · exact strict322
  · exact strict323
  · exact strict324

end ScoreK4From0320To0325
