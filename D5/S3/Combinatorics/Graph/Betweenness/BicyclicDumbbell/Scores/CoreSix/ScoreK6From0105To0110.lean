/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreSix/ScoreK6From0105To0110
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/MostafaOrbitScoresK6
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Certify strict native score inequalities for five six-core representatives. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.NormalizedMargin

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics
open MostafaIndexedAdjacency MostafaCompact
set_option maxRecDepth 40000
set_option maxHeartbeats 0

namespace ScoreK6From0105To0110

private def code105 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[0, 2, 0, 1, 0, 0, 1].get⟩
private def adj105 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 6, 8], [1, 5], [5, 6, 7], [3, 4], [2, 4, 9], [4, 8, 9], [2, 7], [6, 7]]
private def witness105 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (6, 1), (1, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1)], #v[(6, 1), (0, 1), (5, 1), (1, 1), (3, 1), (2, 1), (4, 1), (4, 1), (5, 1), (5, 2)], #v[(1, 1), (5, 1), (0, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(5, 1), (1, 1), (4, 1), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (4, 2)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (2, 2)], #v[(4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 2)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 2), (2, 1), (1, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 2), (0, 1), (1, 1), (1, 1)], #v[(2, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1)], #v[(3, 1), (5, 2), (2, 1), (4, 2), (2, 2), (3, 2), (1, 1), (1, 1), (2, 1), (0, 1)]]
private def scaled105 : Vector Nat 10 := #v[0, 0, 18, 16, 37, 28, 24, 14, 4, 1]
private def vertices105 : Vector code105.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code105.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code105.extra 1))⟩, Sum.inl 4, Sum.inl 5, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code105.extra 3))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code105.extra 6))⟩]
private def edges105 : List (code105.Vertex × code105.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code105.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code105.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code105.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code105.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code105.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code105.extra 3))⟩, Sum.inl 5), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code105.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code105.extra 6))⟩, Sum.inl 5)]

private theorem bfsRaw105 : bfsCheck 10 (adjData adj105) (witnessData witness105) = true :=
  Eq.refl true
private theorem scoresRaw105 : scoresCheck 10 2 (witnessData witness105) scaled105.toList = true :=
  Eq.refl true
private theorem marginRaw105 : marginCheck 10 (adjData adj105) scaled105.toList = true :=
  Eq.refl true
private theorem increasingRaw105 : increasing (vertices105.toList.map (vertexKey code105)) = true :=
  Eq.refl true
private theorem edgesRaw105 : ((orderedEdges code105) == edges105) = true :=
  Eq.refl true
private theorem adjRaw105 :
    ((predecessorsFrom code105 vertices105 edges105).toList == adj105.toList) = true :=
  Eq.refl true

private theorem adjChecked105 :
    (letI := codeOrder code105; indexedPredecessors code105.graph) = adj105 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code105 vertices105 increasingRaw105,
    beq_iff_eq.mp edgesRaw105]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw105)

private theorem strict105 :
    4 * codeD code105 < (Fintype.card code105.Vertex - 6) * codeC code105 :=
  MostafaFinal.strict_of_compact code105 adj105 witness105 scaled105 2
    adjChecked105.symm bfsRaw105 scoresRaw105 marginRaw105

private theorem decoded105 : decodeKey 6 [32, 306, 576, 593, 832, 848, 1105] = some code105 := by
  have hserial : serialCode code105 = [32, 306, 576, 593, 832, 848, 1105] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code105 (by decide) (by decide +kernel)

private def code106 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[0, 2, 0, 1, 0, 1, 0].get⟩
private def adj106 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 6, 8], [1, 5], [5, 6, 9], [3, 4], [2, 4, 7], [6, 8, 9], [2, 7], [4, 7]]
private def witness106 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (6, 1), (1, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 2), (2, 1), (4, 3)], #v[(6, 1), (0, 1), (5, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 2), (6, 3), (4, 1)], #v[(1, 1), (5, 1), (0, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 2), (1, 1), (3, 3)], #v[(5, 1), (1, 1), (4, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 2), (5, 3), (3, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 2), (3, 3), (1, 1)], #v[(4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 2), (4, 3), (2, 1)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 2), (2, 2)], #v[(3, 2), (5, 2), (2, 2), (4, 2), (2, 2), (3, 2), (1, 1), (0, 1), (1, 1), (1, 1)], #v[(2, 1), (6, 3), (1, 1), (5, 3), (3, 3), (4, 3), (2, 2), (1, 1), (0, 1), (2, 1)], #v[(4, 3), (4, 1), (3, 3), (3, 1), (1, 1), (2, 1), (2, 2), (1, 1), (2, 1), (0, 1)]]
private def scaled106 : Vector Nat 10 := #v[0, 0, 59, 48, 115, 84, 90, 36, 10, 20]
private def vertices106 : Vector code106.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code106.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code106.extra 1))⟩, Sum.inl 4, Sum.inl 5, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code106.extra 3))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code106.extra 5))⟩]
private def edges106 : List (code106.Vertex × code106.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code106.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code106.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code106.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code106.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code106.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code106.extra 3))⟩, Sum.inl 5), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code106.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code106.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inl 5)]

private theorem bfsRaw106 : bfsCheck 10 (adjData adj106) (witnessData witness106) = true :=
  Eq.refl true
private theorem scoresRaw106 : scoresCheck 10 6 (witnessData witness106) scaled106.toList = true :=
  Eq.refl true
private theorem marginRaw106 : marginCheck 10 (adjData adj106) scaled106.toList = true :=
  Eq.refl true
private theorem increasingRaw106 : increasing (vertices106.toList.map (vertexKey code106)) = true :=
  Eq.refl true
private theorem edgesRaw106 : ((orderedEdges code106) == edges106) = true :=
  Eq.refl true
private theorem adjRaw106 :
    ((predecessorsFrom code106 vertices106 edges106).toList == adj106.toList) = true :=
  Eq.refl true

private theorem adjChecked106 :
    (letI := codeOrder code106; indexedPredecessors code106.graph) = adj106 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code106 vertices106 increasingRaw106,
    beq_iff_eq.mp edgesRaw106]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw106)

private theorem strict106 :
    4 * codeD code106 < (Fintype.card code106.Vertex - 6) * codeC code106 :=
  MostafaFinal.strict_of_compact code106 adj106 witness106 scaled106 6
    adjChecked106.symm bfsRaw106 scoresRaw106 marginRaw106

private theorem decoded106 : decodeKey 6 [32, 306, 576, 593, 832, 849, 1104] = some code106 := by
  have hserial : serialCode code106 = [32, 306, 576, 593, 832, 849, 1104] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code106 (by decide) (by decide +kernel)

private def code107 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[0, 2, 0, 1, 1, 0, 0].get⟩
private def adj107 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 6, 8], [1, 5], [5, 7, 9], [3, 4], [2, 7, 9], [4, 6, 8], [2, 7], [4, 6]]
private def witness107 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (7, 3), (1, 1), (6, 3), (4, 3), (5, 3), (2, 1), (3, 2), (2, 1), (3, 1)], #v[(7, 3), (0, 1), (6, 3), (1, 1), (3, 1), (2, 1), (5, 2), (4, 1), (5, 1), (4, 1)], #v[(1, 1), (6, 3), (0, 1), (5, 3), (3, 3), (4, 3), (1, 1), (2, 2), (1, 1), (2, 1)], #v[(6, 3), (1, 1), (5, 3), (0, 1), (2, 1), (1, 1), (4, 2), (3, 1), (4, 1), (3, 1)], #v[(4, 3), (3, 1), (3, 3), (2, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 1), (1, 1)], #v[(5, 3), (2, 1), (4, 3), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (3, 1), (2, 1)], #v[(2, 1), (5, 2), (1, 1), (4, 2), (2, 2), (3, 2), (0, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 2), (4, 1), (2, 2), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 2)], #v[(2, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (2, 2), (1, 1), (0, 1), (3, 3)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 2), (3, 3), (0, 1)]]
private def scaled107 : Vector Nat 10 := #v[0, 0, 53, 48, 113, 84, 57, 75, 22, 28]
private def vertices107 : Vector code107.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code107.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code107.extra 1))⟩, Sum.inl 4, Sum.inl 5, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code107.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code107.extra 4))⟩]
private def edges107 : List (code107.Vertex × code107.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code107.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code107.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code107.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code107.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code107.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code107.extra 3))⟩, Sum.inl 5), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code107.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code107.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inl 5)]

private theorem bfsRaw107 : bfsCheck 10 (adjData adj107) (witnessData witness107) = true :=
  Eq.refl true
private theorem scoresRaw107 : scoresCheck 10 6 (witnessData witness107) scaled107.toList = true :=
  Eq.refl true
private theorem marginRaw107 : marginCheck 10 (adjData adj107) scaled107.toList = true :=
  Eq.refl true
private theorem increasingRaw107 : increasing (vertices107.toList.map (vertexKey code107)) = true :=
  Eq.refl true
private theorem edgesRaw107 : ((orderedEdges code107) == edges107) = true :=
  Eq.refl true
private theorem adjRaw107 :
    ((predecessorsFrom code107 vertices107 edges107).toList == adj107.toList) = true :=
  Eq.refl true

private theorem adjChecked107 :
    (letI := codeOrder code107; indexedPredecessors code107.graph) = adj107 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code107 vertices107 increasingRaw107,
    beq_iff_eq.mp edgesRaw107]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw107)

private theorem strict107 :
    4 * codeD code107 < (Fintype.card code107.Vertex - 6) * codeC code107 :=
  MostafaFinal.strict_of_compact code107 adj107 witness107 scaled107 6
    adjChecked107.symm bfsRaw107 scoresRaw107 marginRaw107

private theorem decoded107 : decodeKey 6 [32, 306, 576, 593, 833, 848, 1104] = some code107 := by
  have hserial : serialCode code107 = [32, 306, 576, 593, 833, 848, 1104] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code107 (by decide) (by decide +kernel)

private def code108 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[0, 2, 0, 2, 0, 0, 0].get⟩
private def adj108 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 6, 8], [1, 5], [5, 6, 7], [3, 4], [2, 4, 7], [4, 6, 9], [2, 9], [7, 8]]
private def witness108 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (6, 1), (1, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1)], #v[(6, 1), (0, 1), (5, 1), (1, 1), (3, 1), (2, 1), (4, 1), (4, 1), (6, 2), (5, 1)], #v[(1, 1), (5, 1), (0, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(5, 1), (1, 1), (4, 1), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (5, 2), (4, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (3, 2), (2, 1)], #v[(4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (4, 2), (3, 1)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1)], #v[(2, 1), (6, 2), (1, 1), (5, 2), (3, 2), (4, 2), (2, 1), (2, 1), (0, 1), (1, 1)], #v[(3, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (1, 1), (0, 1)]]
private def scaled108 : Vector Nat 10 := #v[0, 0, 22, 16, 36, 28, 24, 14, 4, 6]
private def vertices108 : Vector code108.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code108.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code108.extra 1))⟩, Sum.inl 4, Sum.inl 5, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code108.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code108.extra 3))⟩]
private def edges108 : List (code108.Vertex × code108.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code108.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code108.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code108.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code108.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code108.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code108.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code108.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code108.extra 3))⟩, Sum.inl 5), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inl 5)]

private theorem bfsRaw108 : bfsCheck 10 (adjData adj108) (witnessData witness108) = true :=
  Eq.refl true
private theorem scoresRaw108 : scoresCheck 10 2 (witnessData witness108) scaled108.toList = true :=
  Eq.refl true
private theorem marginRaw108 : marginCheck 10 (adjData adj108) scaled108.toList = true :=
  Eq.refl true
private theorem increasingRaw108 : increasing (vertices108.toList.map (vertexKey code108)) = true :=
  Eq.refl true
private theorem edgesRaw108 : ((orderedEdges code108) == edges108) = true :=
  Eq.refl true
private theorem adjRaw108 :
    ((predecessorsFrom code108 vertices108 edges108).toList == adj108.toList) = true :=
  Eq.refl true

private theorem adjChecked108 :
    (letI := codeOrder code108; indexedPredecessors code108.graph) = adj108 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code108 vertices108 increasingRaw108,
    beq_iff_eq.mp edgesRaw108]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw108)

private theorem strict108 :
    4 * codeD code108 < (Fintype.card code108.Vertex - 6) * codeC code108 :=
  MostafaFinal.strict_of_compact code108 adj108 witness108 scaled108 2
    adjChecked108.symm bfsRaw108 scoresRaw108 marginRaw108

private theorem decoded108 : decodeKey 6 [32, 306, 576, 594, 832, 848, 1104] = some code108 := by
  have hserial : serialCode code108 = [32, 306, 576, 594, 832, 848, 1104] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code108 (by decide) (by decide +kernel)

private def code109 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[0, 2, 1, 1, 0, 0, 0].get⟩
private def adj109 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 8, 9], [1, 5], [5, 6, 7], [3, 4], [4, 7, 8], [4, 6, 9], [2, 6], [2, 7]]
private def witness109 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (7, 2), (1, 1), (6, 2), (4, 2), (5, 2), (3, 1), (3, 1), (2, 1), (2, 1)], #v[(7, 2), (0, 1), (6, 2), (1, 1), (3, 1), (2, 1), (4, 1), (4, 1), (5, 1), (5, 1)], #v[(1, 1), (6, 2), (0, 1), (5, 2), (3, 2), (4, 2), (2, 1), (2, 1), (1, 1), (1, 1)], #v[(6, 2), (1, 1), (5, 2), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (4, 1)], #v[(4, 2), (3, 1), (3, 2), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (2, 1)], #v[(5, 2), (2, 1), (4, 2), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1)], #v[(2, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1)], #v[(2, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1)]]
private def scaled109 : Vector Nat 10 := #v[0, 0, 18, 16, 36, 28, 18, 18, 12, 12]
private def vertices109 : Vector code109.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code109.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code109.extra 1))⟩, Sum.inl 4, Sum.inl 5, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code109.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code109.extra 3))⟩]
private def edges109 : List (code109.Vertex × code109.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code109.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code109.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code109.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code109.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code109.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code109.extra 2))⟩, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code109.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code109.extra 3))⟩, Sum.inl 5), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inl 5)]

private theorem bfsRaw109 : bfsCheck 10 (adjData adj109) (witnessData witness109) = true :=
  Eq.refl true
private theorem scoresRaw109 : scoresCheck 10 2 (witnessData witness109) scaled109.toList = true :=
  Eq.refl true
private theorem marginRaw109 : marginCheck 10 (adjData adj109) scaled109.toList = true :=
  Eq.refl true
private theorem increasingRaw109 : increasing (vertices109.toList.map (vertexKey code109)) = true :=
  Eq.refl true
private theorem edgesRaw109 : ((orderedEdges code109) == edges109) = true :=
  Eq.refl true
private theorem adjRaw109 :
    ((predecessorsFrom code109 vertices109 edges109).toList == adj109.toList) = true :=
  Eq.refl true

private theorem adjChecked109 :
    (letI := codeOrder code109; indexedPredecessors code109.graph) = adj109 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code109 vertices109 increasingRaw109,
    beq_iff_eq.mp edgesRaw109]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw109)

private theorem strict109 :
    4 * codeD code109 < (Fintype.card code109.Vertex - 6) * codeC code109 :=
  MostafaFinal.strict_of_compact code109 adj109 witness109 scaled109 2
    adjChecked109.symm bfsRaw109 scoresRaw109 marginRaw109

private theorem decoded109 : decodeKey 6 [32, 306, 577, 593, 832, 848, 1104] = some code109 := by
  have hserial : serialCode code109 = [32, 306, 577, 593, 832, 848, 1104] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code109 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [32, 306, 576, 593, 832, 848, 1105],
  [32, 306, 576, 593, 832, 849, 1104],
  [32, 306, 576, 593, 833, 848, 1104],
  [32, 306, 576, 594, 832, 848, 1104],
  [32, 306, 577, 593, 832, 848, 1104]
]

theorem all_strict : MostafaFinal.ScoresOn 6 keys := by
  have decoded : keys.filterMap (decodeKey 6) = [code105, code106, code107, code108, code109] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded105, decoded106, decoded107, decoded108, decoded109]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict105
  · exact strict106
  · exact strict107
  · exact strict108
  · exact strict109

end ScoreK6From0105To0110
