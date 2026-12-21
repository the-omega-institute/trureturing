/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreSix/ScoreK6From0060To0065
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

namespace ScoreK6From0060To0065

private def code60 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[0, 0, 0, 0, 0, 0, 4].get⟩
private def adj60 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 5], [1, 4, 5], [2, 3, 6], [2, 3, 9], [4, 7], [6, 8], [7, 9], [5, 8]]
private def witness60 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (4, 2), (1, 1), (3, 2), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 2), (0, 1), (3, 2), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(1, 1), (3, 2), (0, 1), (2, 2), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 2), (1, 1), (2, 2), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 2), (1, 1), (2, 1), (3, 1), (3, 2)], #v[(2, 1), (2, 1), (1, 1), (1, 1), (2, 2), (0, 1), (3, 2), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (4, 1), (3, 1), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (4, 1), (3, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (3, 2), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled60 : Vector Nat 10 := #v[0, 0, 19, 19, 22, 22, 12, 6, 6, 12]
private def vertices60 : Vector code60.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code60.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code60.extra 6))⟩, Sum.inr ⟨6, (⟨2, by decide⟩ : Fin (code60.extra 6))⟩, Sum.inr ⟨6, (⟨3, by decide⟩ : Fin (code60.extra 6))⟩]
private def edges60 : List (code60.Vertex × code60.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inl 5), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code60.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code60.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code60.extra 6))⟩), (Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code60.extra 6))⟩, Sum.inr ⟨6, (⟨2, by decide⟩ : Fin (code60.extra 6))⟩), (Sum.inr ⟨6, (⟨2, by decide⟩ : Fin (code60.extra 6))⟩, Sum.inr ⟨6, (⟨3, by decide⟩ : Fin (code60.extra 6))⟩), (Sum.inr ⟨6, (⟨3, by decide⟩ : Fin (code60.extra 6))⟩, Sum.inl 5)]

private theorem bfsRaw60 : bfsCheck 10 (adjData adj60) (witnessData witness60) = true :=
  Eq.refl true
private theorem scoresRaw60 : scoresCheck 10 2 (witnessData witness60) scaled60.toList = true :=
  Eq.refl true
private theorem marginRaw60 : marginCheck 10 (adjData adj60) scaled60.toList = true :=
  Eq.refl true
private theorem increasingRaw60 : increasing (vertices60.toList.map (vertexKey code60)) = true :=
  Eq.refl true
private theorem edgesRaw60 : ((orderedEdges code60) == edges60) = true :=
  Eq.refl true
private theorem adjRaw60 :
    ((predecessorsFrom code60 vertices60 edges60).toList == adj60.toList) = true :=
  Eq.refl true

private theorem adjChecked60 :
    (letI := codeOrder code60; indexedPredecessors code60.graph) = adj60 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code60 vertices60 increasingRaw60,
    beq_iff_eq.mp edgesRaw60]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw60)

private theorem strict60 :
    4 * codeD code60 < (Fintype.card code60.Vertex - 6) * codeC code60 :=
  MostafaFinal.strict_of_compact code60 adj60 witness60 scaled60 2
    adjChecked60.symm bfsRaw60 scoresRaw60 marginRaw60

private theorem decoded60 : decodeKey 6 [32, 304, 576, 592, 832, 848, 1108] = some code60 := by
  have hserial : serialCode code60 = [32, 304, 576, 592, 832, 848, 1108] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code60 (by decide) (by decide +kernel)

private def code61 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[0, 0, 0, 0, 0, 1, 3].get⟩
private def adj61 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 5], [1, 4, 6], [2, 3, 7], [2, 6, 9], [3, 5], [4, 8], [7, 9], [5, 8]]
private def witness61 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 2)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 2), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 2), (4, 1), (3, 2), (3, 1), (2, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (3, 2), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled61 : Vector Nat 10 := #v[0, 0, 20, 20, 25, 19, 8, 9, 4, 7]
private def vertices61 : Vector code61.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code61.extra 5))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code61.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code61.extra 6))⟩, Sum.inr ⟨6, (⟨2, by decide⟩ : Fin (code61.extra 6))⟩]
private def edges61 : List (code61.Vertex × code61.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inl 5), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code61.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code61.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code61.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code61.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code61.extra 6))⟩), (Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code61.extra 6))⟩, Sum.inr ⟨6, (⟨2, by decide⟩ : Fin (code61.extra 6))⟩), (Sum.inr ⟨6, (⟨2, by decide⟩ : Fin (code61.extra 6))⟩, Sum.inl 5)]

private theorem bfsRaw61 : bfsCheck 10 (adjData adj61) (witnessData witness61) = true :=
  Eq.refl true
private theorem scoresRaw61 : scoresCheck 10 2 (witnessData witness61) scaled61.toList = true :=
  Eq.refl true
private theorem marginRaw61 : marginCheck 10 (adjData adj61) scaled61.toList = true :=
  Eq.refl true
private theorem increasingRaw61 : increasing (vertices61.toList.map (vertexKey code61)) = true :=
  Eq.refl true
private theorem edgesRaw61 : ((orderedEdges code61) == edges61) = true :=
  Eq.refl true
private theorem adjRaw61 :
    ((predecessorsFrom code61 vertices61 edges61).toList == adj61.toList) = true :=
  Eq.refl true

private theorem adjChecked61 :
    (letI := codeOrder code61; indexedPredecessors code61.graph) = adj61 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code61 vertices61 increasingRaw61,
    beq_iff_eq.mp edgesRaw61]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw61)

private theorem strict61 :
    4 * codeD code61 < (Fintype.card code61.Vertex - 6) * codeC code61 :=
  MostafaFinal.strict_of_compact code61 adj61 witness61 scaled61 2
    adjChecked61.symm bfsRaw61 scoresRaw61 marginRaw61

private theorem decoded61 : decodeKey 6 [32, 304, 576, 592, 832, 849, 1107] = some code61 := by
  have hserial : serialCode code61 = [32, 304, 576, 592, 832, 849, 1107] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code61 (by decide) (by decide +kernel)

private def code62 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[0, 0, 0, 0, 0, 2, 2].get⟩
private def adj62 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 5], [1, 4, 6], [2, 3, 8], [2, 7, 9], [3, 7], [5, 6], [4, 9], [5, 8]]
private def witness62 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (4, 2), (3, 1), (3, 1), (3, 1)], #v[(4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (4, 2), (2, 1), (3, 1), (3, 1), (4, 1)], #v[(1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (2, 1), (2, 1)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (3, 2), (1, 1), (2, 1), (2, 1), (3, 1)], #v[(2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (1, 1), (2, 1)], #v[(2, 1), (4, 2), (1, 1), (3, 2), (2, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(4, 2), (2, 1), (3, 2), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (3, 2), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled62 : Vector Nat 10 := #v[0, 0, 21, 23, 26, 17, 7, 8, 6, 4]
private def vertices62 : Vector code62.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code62.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code62.extra 5))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code62.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code62.extra 6))⟩]
private def edges62 : List (code62.Vertex × code62.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inl 5), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code62.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code62.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code62.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code62.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code62.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code62.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code62.extra 6))⟩), (Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code62.extra 6))⟩, Sum.inl 5)]

private theorem bfsRaw62 : bfsCheck 10 (adjData adj62) (witnessData witness62) = true :=
  Eq.refl true
private theorem scoresRaw62 : scoresCheck 10 2 (witnessData witness62) scaled62.toList = true :=
  Eq.refl true
private theorem marginRaw62 : marginCheck 10 (adjData adj62) scaled62.toList = true :=
  Eq.refl true
private theorem increasingRaw62 : increasing (vertices62.toList.map (vertexKey code62)) = true :=
  Eq.refl true
private theorem edgesRaw62 : ((orderedEdges code62) == edges62) = true :=
  Eq.refl true
private theorem adjRaw62 :
    ((predecessorsFrom code62 vertices62 edges62).toList == adj62.toList) = true :=
  Eq.refl true

private theorem adjChecked62 :
    (letI := codeOrder code62; indexedPredecessors code62.graph) = adj62 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code62 vertices62 increasingRaw62,
    beq_iff_eq.mp edgesRaw62]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw62)

private theorem strict62 :
    4 * codeD code62 < (Fintype.card code62.Vertex - 6) * codeC code62 :=
  MostafaFinal.strict_of_compact code62 adj62 witness62 scaled62 2
    adjChecked62.symm bfsRaw62 scoresRaw62 marginRaw62

private theorem decoded62 : decodeKey 6 [32, 304, 576, 592, 832, 850, 1106] = some code62 := by
  have hserial : serialCode code62 = [32, 304, 576, 592, 832, 850, 1106] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code62 (by decide) (by decide +kernel)

private def code63 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[0, 0, 0, 0, 0, 3, 1].get⟩
private def adj63 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 5], [1, 4, 6], [2, 3, 9], [2, 8, 9], [3, 7], [6, 8], [5, 7], [4, 5]]
private def witness63 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (4, 1), (4, 1), (3, 1), (3, 2)], #v[(4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (4, 2), (2, 1), (3, 1), (4, 1), (3, 1)], #v[(1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (2, 2)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (3, 2), (1, 1), (2, 1), (3, 1), (2, 1)], #v[(2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 2), (2, 1), (3, 1), (3, 2), (1, 1)], #v[(2, 1), (4, 2), (1, 1), (3, 2), (2, 2), (0, 1), (3, 1), (2, 1), (1, 1), (1, 1)], #v[(4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (3, 2), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1)], #v[(3, 2), (3, 1), (2, 2), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1)]]
private def scaled63 : Vector Nat 10 := #v[0, 0, 20, 26, 24, 16, 10, 8, 10, 4]
private def vertices63 : Vector code63.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code63.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code63.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code63.extra 5))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code63.extra 6))⟩]
private def edges63 : List (code63.Vertex × code63.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inl 5), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code63.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code63.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code63.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code63.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code63.extra 5))⟩), (Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code63.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code63.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code63.extra 6))⟩, Sum.inl 5)]

private theorem bfsRaw63 : bfsCheck 10 (adjData adj63) (witnessData witness63) = true :=
  Eq.refl true
private theorem scoresRaw63 : scoresCheck 10 2 (witnessData witness63) scaled63.toList = true :=
  Eq.refl true
private theorem marginRaw63 : marginCheck 10 (adjData adj63) scaled63.toList = true :=
  Eq.refl true
private theorem increasingRaw63 : increasing (vertices63.toList.map (vertexKey code63)) = true :=
  Eq.refl true
private theorem edgesRaw63 : ((orderedEdges code63) == edges63) = true :=
  Eq.refl true
private theorem adjRaw63 :
    ((predecessorsFrom code63 vertices63 edges63).toList == adj63.toList) = true :=
  Eq.refl true

private theorem adjChecked63 :
    (letI := codeOrder code63; indexedPredecessors code63.graph) = adj63 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code63 vertices63 increasingRaw63,
    beq_iff_eq.mp edgesRaw63]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw63)

private theorem strict63 :
    4 * codeD code63 < (Fintype.card code63.Vertex - 6) * codeC code63 :=
  MostafaFinal.strict_of_compact code63 adj63 witness63 scaled63 2
    adjChecked63.symm bfsRaw63 scoresRaw63 marginRaw63

private theorem decoded63 : decodeKey 6 [32, 304, 576, 592, 832, 851, 1105] = some code63 := by
  have hserial : serialCode code63 = [32, 304, 576, 592, 832, 851, 1105] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code63 (by decide) (by decide +kernel)

private def code64 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[0, 0, 0, 0, 0, 4, 0].get⟩
private def adj64 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 5], [1, 4, 6], [2, 3, 5], [2, 4, 9], [3, 7], [6, 8], [7, 9], [5, 8]]
private def witness64 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 2), (3, 1), (4, 2), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (4, 1), (3, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled64 : Vector Nat 10 := #v[0, 0, 16, 28, 24, 18, 12, 8, 8, 12]
private def vertices64 : Vector code64.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code64.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code64.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code64.extra 5))⟩, Sum.inr ⟨5, (⟨3, by decide⟩ : Fin (code64.extra 5))⟩]
private def edges64 : List (code64.Vertex × code64.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inl 5), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code64.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code64.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code64.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code64.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code64.extra 5))⟩), (Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code64.extra 5))⟩, Sum.inr ⟨5, (⟨3, by decide⟩ : Fin (code64.extra 5))⟩), (Sum.inr ⟨5, (⟨3, by decide⟩ : Fin (code64.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inl 5)]

private theorem bfsRaw64 : bfsCheck 10 (adjData adj64) (witnessData witness64) = true :=
  Eq.refl true
private theorem scoresRaw64 : scoresCheck 10 2 (witnessData witness64) scaled64.toList = true :=
  Eq.refl true
private theorem marginRaw64 : marginCheck 10 (adjData adj64) scaled64.toList = true :=
  Eq.refl true
private theorem increasingRaw64 : increasing (vertices64.toList.map (vertexKey code64)) = true :=
  Eq.refl true
private theorem edgesRaw64 : ((orderedEdges code64) == edges64) = true :=
  Eq.refl true
private theorem adjRaw64 :
    ((predecessorsFrom code64 vertices64 edges64).toList == adj64.toList) = true :=
  Eq.refl true

private theorem adjChecked64 :
    (letI := codeOrder code64; indexedPredecessors code64.graph) = adj64 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code64 vertices64 increasingRaw64,
    beq_iff_eq.mp edgesRaw64]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw64)

private theorem strict64 :
    4 * codeD code64 < (Fintype.card code64.Vertex - 6) * codeC code64 :=
  MostafaFinal.strict_of_compact code64 adj64 witness64 scaled64 2
    adjChecked64.symm bfsRaw64 scoresRaw64 marginRaw64

private theorem decoded64 : decodeKey 6 [32, 304, 576, 592, 832, 852, 1104] = some code64 := by
  have hserial : serialCode code64 = [32, 304, 576, 592, 832, 852, 1104] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code64 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [32, 304, 576, 592, 832, 848, 1108],
  [32, 304, 576, 592, 832, 849, 1107],
  [32, 304, 576, 592, 832, 850, 1106],
  [32, 304, 576, 592, 832, 851, 1105],
  [32, 304, 576, 592, 832, 852, 1104]
]

theorem all_strict : MostafaFinal.ScoresOn 6 keys := by
  have decoded : keys.filterMap (decodeKey 6) = [code60, code61, code62, code63, code64] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded60, decoded61, decoded62, decoded63, decoded64]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict60
  · exact strict61
  · exact strict62
  · exact strict63
  · exact strict64

end ScoreK6From0060To0065
