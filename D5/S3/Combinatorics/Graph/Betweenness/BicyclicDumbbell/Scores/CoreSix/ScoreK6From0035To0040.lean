/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreSix/ScoreK6From0035To0040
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

namespace ScoreK6From0035To0040

private def code35 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 4, 4].get, #v[2, 3, 3, 4, 5, 5, 5].get, #v[0, 0, 0, 0, 2, 0, 2].get⟩
private def adj35 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 3, 4], [1, 2, 6], [2, 5, 8], [4, 7, 9], [3, 7], [5, 6], [4, 9], [5, 8]]
private def witness35 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (4, 2), (3, 1), (4, 2)], #v[(3, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 2), (2, 1), (3, 1), (4, 1), (5, 3)], #v[(1, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (2, 1), (3, 2), (2, 1), (3, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 2), (1, 1), (2, 1), (3, 1), (4, 3)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (3, 2), (2, 1), (1, 1), (2, 2)], #v[(3, 1), (4, 2), (2, 1), (3, 2), (1, 1), (0, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 2), (2, 1), (0, 1), (1, 1), (4, 3), (3, 1)], #v[(4, 2), (3, 1), (3, 2), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 2), (4, 3), (3, 2), (0, 1), (1, 1)], #v[(4, 2), (5, 3), (3, 2), (4, 3), (2, 2), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled35 : Vector Nat 10 := #v[0, 0, 91, 71, 78, 54, 28, 29, 13, 8]
private def vertices35 : Vector code35.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code35.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code35.extra 4))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code35.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code35.extra 6))⟩]
private def edges35 : List (code35.Vertex × code35.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code35.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code35.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code35.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code35.extra 4))⟩, Sum.inl 5), (Sum.inl 4, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code35.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code35.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code35.extra 6))⟩), (Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code35.extra 6))⟩, Sum.inl 5)]

private theorem bfsRaw35 : bfsCheck 10 (adjData adj35) (witnessData witness35) = true :=
  Eq.refl true
private theorem scoresRaw35 : scoresCheck 10 6 (witnessData witness35) scaled35.toList = true :=
  Eq.refl true
private theorem marginRaw35 : marginCheck 10 (adjData adj35) scaled35.toList = true :=
  Eq.refl true
private theorem increasingRaw35 : increasing (vertices35.toList.map (vertexKey code35)) = true :=
  Eq.refl true
private theorem edgesRaw35 : ((orderedEdges code35) == edges35) = true :=
  Eq.refl true
private theorem adjRaw35 :
    ((predecessorsFrom code35 vertices35 edges35).toList == adj35.toList) = true :=
  Eq.refl true

private theorem adjChecked35 :
    (letI := codeOrder code35; indexedPredecessors code35.graph) = adj35 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code35 vertices35 increasingRaw35,
    beq_iff_eq.mp edgesRaw35]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw35)

private theorem strict35 :
    4 * codeD code35 < (Fintype.card code35.Vertex - 6) * codeC code35 :=
  MostafaFinal.strict_of_compact code35 adj35 witness35 scaled35 6
    adjChecked35.symm bfsRaw35 scoresRaw35 marginRaw35

private theorem decoded35 : decodeKey 6 [32, 304, 560, 576, 850, 1104, 1106] = some code35 := by
  have hserial : serialCode code35 = [32, 304, 560, 576, 850, 1104, 1106] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code35 (by decide) (by decide +kernel)

private def code36 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 4, 4].get, #v[2, 3, 3, 4, 5, 5, 5].get, #v[0, 0, 0, 0, 2, 1, 1].get⟩
private def adj36 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 3, 4], [1, 2, 6], [2, 8, 9], [7, 8, 9], [3, 7], [5, 6], [4, 5], [4, 5]]
private def witness36 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 2), (3, 1), (4, 1), (3, 1), (3, 1)], #v[(3, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(1, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 2), (2, 1), (3, 1), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 2), (3, 1), (3, 2), (1, 1), (1, 1)], #v[(4, 2), (4, 1), (3, 2), (3, 1), (2, 2), (0, 1), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (3, 2), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 2)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (3, 1), (2, 1), (2, 2), (0, 1)]]
private def scaled36 : Vector Nat 10 := #v[0, 0, 30, 26, 21, 11, 12, 10, 4, 4]
private def vertices36 : Vector code36.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code36.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code36.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code36.extra 5))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code36.extra 6))⟩]
private def edges36 : List (code36.Vertex × code36.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code36.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code36.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code36.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code36.extra 4))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code36.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code36.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code36.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code36.extra 6))⟩, Sum.inl 5)]

private theorem bfsRaw36 : bfsCheck 10 (adjData adj36) (witnessData witness36) = true :=
  Eq.refl true
private theorem scoresRaw36 : scoresCheck 10 2 (witnessData witness36) scaled36.toList = true :=
  Eq.refl true
private theorem marginRaw36 : marginCheck 10 (adjData adj36) scaled36.toList = true :=
  Eq.refl true
private theorem increasingRaw36 : increasing (vertices36.toList.map (vertexKey code36)) = true :=
  Eq.refl true
private theorem edgesRaw36 : ((orderedEdges code36) == edges36) = true :=
  Eq.refl true
private theorem adjRaw36 :
    ((predecessorsFrom code36 vertices36 edges36).toList == adj36.toList) = true :=
  Eq.refl true

private theorem adjChecked36 :
    (letI := codeOrder code36; indexedPredecessors code36.graph) = adj36 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code36 vertices36 increasingRaw36,
    beq_iff_eq.mp edgesRaw36]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw36)

private theorem strict36 :
    4 * codeD code36 < (Fintype.card code36.Vertex - 6) * codeC code36 :=
  MostafaFinal.strict_of_compact code36 adj36 witness36 scaled36 2
    adjChecked36.symm bfsRaw36 scoresRaw36 marginRaw36

private theorem decoded36 : decodeKey 6 [32, 304, 560, 576, 850, 1105, 1105] = some code36 := by
  have hserial : serialCode code36 = [32, 304, 560, 576, 850, 1105, 1105] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code36 (by decide) (by decide +kernel)

private def code37 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 4, 4].get, #v[2, 3, 3, 4, 5, 5, 5].get, #v[0, 0, 0, 1, 1, 0, 2].get⟩
private def adj37 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 3, 6], [1, 2, 7], [5, 6, 8], [4, 7, 9], [2, 4], [3, 5], [4, 9], [5, 8]]
private def witness37 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (2, 1), (3, 1), (4, 1), (5, 3)], #v[(3, 1), (0, 1), (2, 1), (1, 1), (4, 2), (3, 1), (3, 1), (2, 1), (5, 3), (4, 1)], #v[(1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (1, 1), (2, 1), (3, 1), (4, 3)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (2, 1), (1, 1), (4, 3), (3, 1)], #v[(3, 1), (4, 2), (2, 1), (3, 2), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 2)], #v[(4, 2), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 2), (2, 1), (3, 2)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 2), (0, 1), (3, 2), (2, 1)], #v[(4, 1), (5, 3), (3, 1), (4, 3), (1, 1), (2, 2), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(5, 3), (4, 1), (4, 3), (3, 1), (2, 2), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled37 : Vector Nat 10 := #v[0, 0, 73, 73, 61, 61, 48, 48, 10, 10]
private def vertices37 : Vector code37.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code37.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code37.extra 4))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code37.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code37.extra 6))⟩]
private def edges37 : List (code37.Vertex × code37.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code37.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code37.extra 3))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code37.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code37.extra 4))⟩, Sum.inl 5), (Sum.inl 4, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code37.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code37.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code37.extra 6))⟩), (Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code37.extra 6))⟩, Sum.inl 5)]

private theorem bfsRaw37 : bfsCheck 10 (adjData adj37) (witnessData witness37) = true :=
  Eq.refl true
private theorem scoresRaw37 : scoresCheck 10 6 (witnessData witness37) scaled37.toList = true :=
  Eq.refl true
private theorem marginRaw37 : marginCheck 10 (adjData adj37) scaled37.toList = true :=
  Eq.refl true
private theorem increasingRaw37 : increasing (vertices37.toList.map (vertexKey code37)) = true :=
  Eq.refl true
private theorem edgesRaw37 : ((orderedEdges code37) == edges37) = true :=
  Eq.refl true
private theorem adjRaw37 :
    ((predecessorsFrom code37 vertices37 edges37).toList == adj37.toList) = true :=
  Eq.refl true

private theorem adjChecked37 :
    (letI := codeOrder code37; indexedPredecessors code37.graph) = adj37 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code37 vertices37 increasingRaw37,
    beq_iff_eq.mp edgesRaw37]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw37)

private theorem strict37 :
    4 * codeD code37 < (Fintype.card code37.Vertex - 6) * codeC code37 :=
  MostafaFinal.strict_of_compact code37 adj37 witness37 scaled37 6
    adjChecked37.symm bfsRaw37 scoresRaw37 marginRaw37

private theorem decoded37 : decodeKey 6 [32, 304, 560, 577, 849, 1104, 1106] = some code37 := by
  have hserial : serialCode code37 = [32, 304, 560, 577, 849, 1104, 1106] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code37 (by decide) (by decide +kernel)

private def code38 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 4, 4].get, #v[2, 3, 3, 4, 5, 5, 5].get, #v[0, 0, 0, 1, 1, 1, 1].get⟩
private def adj38 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 3, 6], [1, 2, 7], [6, 8, 9], [7, 8, 9], [2, 4], [3, 5], [4, 5], [4, 5]]
private def witness38 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(3, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (3, 1), (2, 1), (4, 1), (4, 1)], #v[(1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (3, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (0, 1), (2, 2), (1, 1), (3, 2), (1, 1), (1, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (2, 2), (0, 1), (3, 2), (1, 1), (1, 1), (1, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (3, 2), (0, 1), (3, 1), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 2), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1)], #v[(4, 1), (4, 1), (3, 1), (3, 1), (1, 1), (1, 1), (2, 1), (2, 1), (0, 1), (2, 2)], #v[(4, 1), (4, 1), (3, 1), (3, 1), (1, 1), (1, 1), (2, 1), (2, 1), (2, 2), (0, 1)]]
private def scaled38 : Vector Nat 10 := #v[0, 0, 26, 26, 15, 15, 16, 16, 3, 3]
private def vertices38 : Vector code38.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code38.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code38.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code38.extra 5))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code38.extra 6))⟩]
private def edges38 : List (code38.Vertex × code38.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code38.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code38.extra 3))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code38.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code38.extra 4))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code38.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code38.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code38.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code38.extra 6))⟩, Sum.inl 5)]

private theorem bfsRaw38 : bfsCheck 10 (adjData adj38) (witnessData witness38) = true :=
  Eq.refl true
private theorem scoresRaw38 : scoresCheck 10 2 (witnessData witness38) scaled38.toList = true :=
  Eq.refl true
private theorem marginRaw38 : marginCheck 10 (adjData adj38) scaled38.toList = true :=
  Eq.refl true
private theorem increasingRaw38 : increasing (vertices38.toList.map (vertexKey code38)) = true :=
  Eq.refl true
private theorem edgesRaw38 : ((orderedEdges code38) == edges38) = true :=
  Eq.refl true
private theorem adjRaw38 :
    ((predecessorsFrom code38 vertices38 edges38).toList == adj38.toList) = true :=
  Eq.refl true

private theorem adjChecked38 :
    (letI := codeOrder code38; indexedPredecessors code38.graph) = adj38 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code38 vertices38 increasingRaw38,
    beq_iff_eq.mp edgesRaw38]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw38)

private theorem strict38 :
    4 * codeD code38 < (Fintype.card code38.Vertex - 6) * codeC code38 :=
  MostafaFinal.strict_of_compact code38 adj38 witness38 scaled38 2
    adjChecked38.symm bfsRaw38 scoresRaw38 marginRaw38

private theorem decoded38 : decodeKey 6 [32, 304, 560, 577, 849, 1105, 1105] = some code38 := by
  have hserial : serialCode code38 = [32, 304, 560, 577, 849, 1105, 1105] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code38 (by decide) (by decide +kernel)

private def code39 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 4, 4].get, #v[2, 3, 3, 4, 5, 5, 5].get, #v[0, 0, 1, 0, 0, 0, 3].get⟩
private def adj39 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 6], [1, 5, 6], [2, 5, 7], [3, 4, 9], [2, 3], [4, 8], [7, 9], [5, 8]]
private def witness39 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(4, 1), (0, 1), (3, 1), (1, 1), (3, 1), (2, 1), (2, 1), (4, 1), (4, 1), (3, 1)], #v[(1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (4, 1), (3, 1), (3, 1), (2, 1), (2, 1), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled39 : Vector Nat 10 := #v[0, 0, 21, 21, 25, 25, 8, 7, 2, 7]
private def vertices39 : Vector code39.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code39.extra 2))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code39.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code39.extra 6))⟩, Sum.inr ⟨6, (⟨2, by decide⟩ : Fin (code39.extra 6))⟩]
private def edges39 : List (code39.Vertex × code39.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code39.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code39.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code39.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code39.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code39.extra 6))⟩), (Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code39.extra 6))⟩, Sum.inr ⟨6, (⟨2, by decide⟩ : Fin (code39.extra 6))⟩), (Sum.inr ⟨6, (⟨2, by decide⟩ : Fin (code39.extra 6))⟩, Sum.inl 5)]

private theorem bfsRaw39 : bfsCheck 10 (adjData adj39) (witnessData witness39) = true :=
  Eq.refl true
private theorem scoresRaw39 : scoresCheck 10 2 (witnessData witness39) scaled39.toList = true :=
  Eq.refl true
private theorem marginRaw39 : marginCheck 10 (adjData adj39) scaled39.toList = true :=
  Eq.refl true
private theorem increasingRaw39 : increasing (vertices39.toList.map (vertexKey code39)) = true :=
  Eq.refl true
private theorem edgesRaw39 : ((orderedEdges code39) == edges39) = true :=
  Eq.refl true
private theorem adjRaw39 :
    ((predecessorsFrom code39 vertices39 edges39).toList == adj39.toList) = true :=
  Eq.refl true

private theorem adjChecked39 :
    (letI := codeOrder code39; indexedPredecessors code39.graph) = adj39 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code39 vertices39 increasingRaw39,
    beq_iff_eq.mp edgesRaw39]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw39)

private theorem strict39 :
    4 * codeD code39 < (Fintype.card code39.Vertex - 6) * codeC code39 :=
  MostafaFinal.strict_of_compact code39 adj39 witness39 scaled39 2
    adjChecked39.symm bfsRaw39 scoresRaw39 marginRaw39

private theorem decoded39 : decodeKey 6 [32, 304, 561, 576, 848, 1104, 1107] = some code39 := by
  have hserial : serialCode code39 = [32, 304, 561, 576, 848, 1104, 1107] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code39 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [32, 304, 560, 576, 850, 1104, 1106],
  [32, 304, 560, 576, 850, 1105, 1105],
  [32, 304, 560, 577, 849, 1104, 1106],
  [32, 304, 560, 577, 849, 1105, 1105],
  [32, 304, 561, 576, 848, 1104, 1107]
]

theorem all_strict : MostafaFinal.ScoresOn 6 keys := by
  have decoded : keys.filterMap (decodeKey 6) = [code35, code36, code37, code38, code39] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded35, decoded36, decoded37, decoded38, decoded39]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict35
  · exact strict36
  · exact strict37
  · exact strict38
  · exact strict39

end ScoreK6From0035To0040
