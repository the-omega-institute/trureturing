/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreSix/ScoreK6From0030To0035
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

namespace ScoreK6From0030To0035

private def code30 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 4, 4].get, #v[2, 3, 3, 4, 5, 5, 5].get, #v[0, 0, 0, 0, 0, 0, 4].get⟩
private def adj30 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 3, 4], [1, 2, 5], [2, 5, 6], [3, 4, 9], [4, 7], [6, 8], [7, 9], [5, 8]]
private def witness30 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (3, 1), (4, 1), (5, 3), (4, 2)], #v[(3, 1), (0, 1), (2, 1), (1, 1), (3, 2), (2, 1), (4, 2), (5, 3), (4, 1), (3, 1)], #v[(1, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 2), (2, 1), (3, 1), (4, 3), (3, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 2), (1, 1), (3, 2), (4, 3), (3, 1), (2, 1)], #v[(2, 1), (3, 2), (1, 1), (2, 2), (0, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 2), (2, 1), (2, 2), (1, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (4, 2), (2, 1), (3, 2), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(4, 1), (5, 3), (3, 1), (4, 3), (2, 1), (3, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 3), (4, 1), (4, 3), (3, 1), (3, 2), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 2), (3, 1), (3, 2), (2, 1), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled30 : Vector Nat 10 := #v[0, 0, 64, 64, 76, 76, 36, 16, 16, 36]
private def vertices30 : Vector code30.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code30.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code30.extra 6))⟩, Sum.inr ⟨6, (⟨2, by decide⟩ : Fin (code30.extra 6))⟩, Sum.inr ⟨6, (⟨3, by decide⟩ : Fin (code30.extra 6))⟩]
private def edges30 : List (code30.Vertex × code30.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code30.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code30.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code30.extra 6))⟩), (Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code30.extra 6))⟩, Sum.inr ⟨6, (⟨2, by decide⟩ : Fin (code30.extra 6))⟩), (Sum.inr ⟨6, (⟨2, by decide⟩ : Fin (code30.extra 6))⟩, Sum.inr ⟨6, (⟨3, by decide⟩ : Fin (code30.extra 6))⟩), (Sum.inr ⟨6, (⟨3, by decide⟩ : Fin (code30.extra 6))⟩, Sum.inl 5)]

private theorem bfsRaw30 : bfsCheck 10 (adjData adj30) (witnessData witness30) = true :=
  Eq.refl true
private theorem scoresRaw30 : scoresCheck 10 6 (witnessData witness30) scaled30.toList = true :=
  Eq.refl true
private theorem marginRaw30 : marginCheck 10 (adjData adj30) scaled30.toList = true :=
  Eq.refl true
private theorem increasingRaw30 : increasing (vertices30.toList.map (vertexKey code30)) = true :=
  Eq.refl true
private theorem edgesRaw30 : ((orderedEdges code30) == edges30) = true :=
  Eq.refl true
private theorem adjRaw30 :
    ((predecessorsFrom code30 vertices30 edges30).toList == adj30.toList) = true :=
  Eq.refl true

private theorem adjChecked30 :
    (letI := codeOrder code30; indexedPredecessors code30.graph) = adj30 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code30 vertices30 increasingRaw30,
    beq_iff_eq.mp edgesRaw30]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw30)

private theorem strict30 :
    4 * codeD code30 < (Fintype.card code30.Vertex - 6) * codeC code30 :=
  MostafaFinal.strict_of_compact code30 adj30 witness30 scaled30 6
    adjChecked30.symm bfsRaw30 scoresRaw30 marginRaw30

private theorem decoded30 : decodeKey 6 [32, 304, 560, 576, 848, 1104, 1108] = some code30 := by
  have hserial : serialCode code30 = [32, 304, 560, 576, 848, 1104, 1108] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code30 (by decide) (by decide +kernel)

private def code31 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 4, 4].get, #v[2, 3, 3, 4, 5, 5, 5].get, #v[0, 0, 0, 0, 0, 1, 3].get⟩
private def adj31 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 3, 4], [1, 2, 5], [2, 6, 7], [3, 6, 9], [4, 5], [4, 8], [7, 9], [5, 8]]
private def witness31 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (4, 1)], #v[(3, 1), (0, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(1, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (4, 1), (3, 1), (3, 1), (2, 1), (2, 1), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (3, 2), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled31 : Vector Nat 10 := #v[0, 0, 24, 24, 20, 20, 4, 8, 4, 8]
private def vertices31 : Vector code31.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code31.extra 5))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code31.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code31.extra 6))⟩, Sum.inr ⟨6, (⟨2, by decide⟩ : Fin (code31.extra 6))⟩]
private def edges31 : List (code31.Vertex × code31.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code31.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code31.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code31.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code31.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code31.extra 6))⟩), (Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code31.extra 6))⟩, Sum.inr ⟨6, (⟨2, by decide⟩ : Fin (code31.extra 6))⟩), (Sum.inr ⟨6, (⟨2, by decide⟩ : Fin (code31.extra 6))⟩, Sum.inl 5)]

private theorem bfsRaw31 : bfsCheck 10 (adjData adj31) (witnessData witness31) = true :=
  Eq.refl true
private theorem scoresRaw31 : scoresCheck 10 2 (witnessData witness31) scaled31.toList = true :=
  Eq.refl true
private theorem marginRaw31 : marginCheck 10 (adjData adj31) scaled31.toList = true :=
  Eq.refl true
private theorem increasingRaw31 : increasing (vertices31.toList.map (vertexKey code31)) = true :=
  Eq.refl true
private theorem edgesRaw31 : ((orderedEdges code31) == edges31) = true :=
  Eq.refl true
private theorem adjRaw31 :
    ((predecessorsFrom code31 vertices31 edges31).toList == adj31.toList) = true :=
  Eq.refl true

private theorem adjChecked31 :
    (letI := codeOrder code31; indexedPredecessors code31.graph) = adj31 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code31 vertices31 increasingRaw31,
    beq_iff_eq.mp edgesRaw31]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw31)

private theorem strict31 :
    4 * codeD code31 < (Fintype.card code31.Vertex - 6) * codeC code31 :=
  MostafaFinal.strict_of_compact code31 adj31 witness31 scaled31 2
    adjChecked31.symm bfsRaw31 scoresRaw31 marginRaw31

private theorem decoded31 : decodeKey 6 [32, 304, 560, 576, 848, 1105, 1107] = some code31 := by
  have hserial : serialCode code31 = [32, 304, 560, 576, 848, 1105, 1107] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code31 (by decide) (by decide +kernel)

private def code32 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 4, 4].get, #v[2, 3, 3, 4, 5, 5, 5].get, #v[0, 0, 0, 0, 0, 2, 2].get⟩
private def adj32 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 3, 4], [1, 2, 5], [2, 6, 8], [3, 7, 9], [4, 7], [5, 6], [4, 9], [5, 8]]
private def witness32 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (4, 2), (3, 1), (4, 2)], #v[(3, 1), (0, 1), (2, 1), (1, 1), (3, 1), (2, 1), (4, 2), (3, 1), (4, 2), (3, 1)], #v[(1, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (2, 1), (3, 2), (2, 1), (3, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (1, 1), (3, 2), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 3), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 3), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (4, 2), (2, 1), (3, 2), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(4, 2), (3, 1), (3, 2), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(3, 1), (4, 2), (2, 1), (3, 2), (1, 1), (2, 1), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(4, 2), (3, 1), (3, 2), (2, 1), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled32 : Vector Nat 10 := #v[0, 0, 74, 74, 60, 60, 17, 17, 17, 17]
private def vertices32 : Vector code32.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code32.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code32.extra 5))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code32.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code32.extra 6))⟩]
private def edges32 : List (code32.Vertex × code32.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code32.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code32.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code32.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code32.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code32.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code32.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code32.extra 6))⟩), (Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code32.extra 6))⟩, Sum.inl 5)]

private theorem bfsRaw32 : bfsCheck 10 (adjData adj32) (witnessData witness32) = true :=
  Eq.refl true
private theorem scoresRaw32 : scoresCheck 10 6 (witnessData witness32) scaled32.toList = true :=
  Eq.refl true
private theorem marginRaw32 : marginCheck 10 (adjData adj32) scaled32.toList = true :=
  Eq.refl true
private theorem increasingRaw32 : increasing (vertices32.toList.map (vertexKey code32)) = true :=
  Eq.refl true
private theorem edgesRaw32 : ((orderedEdges code32) == edges32) = true :=
  Eq.refl true
private theorem adjRaw32 :
    ((predecessorsFrom code32 vertices32 edges32).toList == adj32.toList) = true :=
  Eq.refl true

private theorem adjChecked32 :
    (letI := codeOrder code32; indexedPredecessors code32.graph) = adj32 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code32 vertices32 increasingRaw32,
    beq_iff_eq.mp edgesRaw32]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw32)

private theorem strict32 :
    4 * codeD code32 < (Fintype.card code32.Vertex - 6) * codeC code32 :=
  MostafaFinal.strict_of_compact code32 adj32 witness32 scaled32 6
    adjChecked32.symm bfsRaw32 scoresRaw32 marginRaw32

private theorem decoded32 : decodeKey 6 [32, 304, 560, 576, 848, 1106, 1106] = some code32 := by
  have hserial : serialCode code32 = [32, 304, 560, 576, 848, 1106, 1106] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code32 (by decide) (by decide +kernel)

private def code33 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 4, 4].get, #v[2, 3, 3, 4, 5, 5, 5].get, #v[0, 0, 0, 0, 1, 0, 3].get⟩
private def adj33 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 3, 4], [1, 2, 6], [2, 5, 7], [4, 6, 9], [3, 5], [4, 8], [7, 9], [5, 8]]
private def witness33 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (4, 1)], #v[(3, 1), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(1, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (5, 2), (3, 1), (4, 2), (2, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled33 : Vector Nat 10 := #v[0, 0, 26, 20, 26, 20, 10, 8, 2, 6]
private def vertices33 : Vector code33.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code33.extra 4))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code33.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code33.extra 6))⟩, Sum.inr ⟨6, (⟨2, by decide⟩ : Fin (code33.extra 6))⟩]
private def edges33 : List (code33.Vertex × code33.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code33.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code33.extra 4))⟩, Sum.inl 5), (Sum.inl 4, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code33.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code33.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code33.extra 6))⟩), (Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code33.extra 6))⟩, Sum.inr ⟨6, (⟨2, by decide⟩ : Fin (code33.extra 6))⟩), (Sum.inr ⟨6, (⟨2, by decide⟩ : Fin (code33.extra 6))⟩, Sum.inl 5)]

private theorem bfsRaw33 : bfsCheck 10 (adjData adj33) (witnessData witness33) = true :=
  Eq.refl true
private theorem scoresRaw33 : scoresCheck 10 2 (witnessData witness33) scaled33.toList = true :=
  Eq.refl true
private theorem marginRaw33 : marginCheck 10 (adjData adj33) scaled33.toList = true :=
  Eq.refl true
private theorem increasingRaw33 : increasing (vertices33.toList.map (vertexKey code33)) = true :=
  Eq.refl true
private theorem edgesRaw33 : ((orderedEdges code33) == edges33) = true :=
  Eq.refl true
private theorem adjRaw33 :
    ((predecessorsFrom code33 vertices33 edges33).toList == adj33.toList) = true :=
  Eq.refl true

private theorem adjChecked33 :
    (letI := codeOrder code33; indexedPredecessors code33.graph) = adj33 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code33 vertices33 increasingRaw33,
    beq_iff_eq.mp edgesRaw33]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw33)

private theorem strict33 :
    4 * codeD code33 < (Fintype.card code33.Vertex - 6) * codeC code33 :=
  MostafaFinal.strict_of_compact code33 adj33 witness33 scaled33 2
    adjChecked33.symm bfsRaw33 scoresRaw33 marginRaw33

private theorem decoded33 : decodeKey 6 [32, 304, 560, 576, 849, 1104, 1107] = some code33 := by
  have hserial : serialCode code33 = [32, 304, 560, 576, 849, 1104, 1107] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code33 (by decide) (by decide +kernel)

private def code34 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 4, 4].get, #v[2, 3, 3, 4, 5, 5, 5].get, #v[0, 0, 0, 0, 1, 1, 2].get⟩
private def adj34 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 3, 4], [1, 2, 6], [2, 7, 8], [6, 7, 9], [3, 5], [4, 5], [4, 9], [5, 8]]
private def witness34 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 2), (3, 1), (3, 1), (3, 1), (4, 1)], #v[(3, 1), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (4, 2), (4, 1), (4, 1)], #v[(1, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 2), (2, 1), (2, 1), (2, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (1, 1), (3, 2), (3, 1), (3, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 2), (1, 1), (1, 1), (2, 1)], #v[(4, 2), (3, 1), (3, 2), (2, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 2), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1)], #v[(3, 1), (4, 2), (2, 1), (3, 2), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(4, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled34 : Vector Nat 10 := #v[0, 0, 27, 23, 22, 15, 12, 5, 6, 4]
private def vertices34 : Vector code34.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code34.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code34.extra 5))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code34.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code34.extra 6))⟩]
private def edges34 : List (code34.Vertex × code34.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code34.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code34.extra 4))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code34.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code34.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code34.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code34.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code34.extra 6))⟩), (Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code34.extra 6))⟩, Sum.inl 5)]

private theorem bfsRaw34 : bfsCheck 10 (adjData adj34) (witnessData witness34) = true :=
  Eq.refl true
private theorem scoresRaw34 : scoresCheck 10 2 (witnessData witness34) scaled34.toList = true :=
  Eq.refl true
private theorem marginRaw34 : marginCheck 10 (adjData adj34) scaled34.toList = true :=
  Eq.refl true
private theorem increasingRaw34 : increasing (vertices34.toList.map (vertexKey code34)) = true :=
  Eq.refl true
private theorem edgesRaw34 : ((orderedEdges code34) == edges34) = true :=
  Eq.refl true
private theorem adjRaw34 :
    ((predecessorsFrom code34 vertices34 edges34).toList == adj34.toList) = true :=
  Eq.refl true

private theorem adjChecked34 :
    (letI := codeOrder code34; indexedPredecessors code34.graph) = adj34 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code34 vertices34 increasingRaw34,
    beq_iff_eq.mp edgesRaw34]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw34)

private theorem strict34 :
    4 * codeD code34 < (Fintype.card code34.Vertex - 6) * codeC code34 :=
  MostafaFinal.strict_of_compact code34 adj34 witness34 scaled34 2
    adjChecked34.symm bfsRaw34 scoresRaw34 marginRaw34

private theorem decoded34 : decodeKey 6 [32, 304, 560, 576, 849, 1105, 1106] = some code34 := by
  have hserial : serialCode code34 = [32, 304, 560, 576, 849, 1105, 1106] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code34 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [32, 304, 560, 576, 848, 1104, 1108],
  [32, 304, 560, 576, 848, 1105, 1107],
  [32, 304, 560, 576, 848, 1106, 1106],
  [32, 304, 560, 576, 849, 1104, 1107],
  [32, 304, 560, 576, 849, 1105, 1106]
]

theorem all_strict : MostafaFinal.ScoresOn 6 keys := by
  have decoded : keys.filterMap (decodeKey 6) = [code30, code31, code32, code33, code34] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded30, decoded31, decoded32, decoded33, decoded34]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict30
  · exact strict31
  · exact strict32
  · exact strict33
  · exact strict34

end ScoreK6From0030To0035
