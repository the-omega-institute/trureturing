/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreSix/ScoreK6From0065To0070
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

namespace ScoreK6From0065To0070

private def code65 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[0, 0, 0, 0, 1, 1, 2].get⟩
private def adj65 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 5], [1, 6, 7], [2, 6, 8], [2, 7, 9], [3, 4], [3, 5], [4, 9], [5, 8]]
private def witness65 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (5, 2), (1, 1), (4, 2), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1), (3, 1)], #v[(5, 2), (0, 1), (4, 2), (1, 1), (3, 1), (3, 1), (2, 1), (2, 1), (4, 1), (4, 1)], #v[(1, 1), (4, 2), (0, 1), (3, 2), (1, 1), (1, 1), (2, 1), (2, 1), (2, 1), (2, 1)], #v[(4, 2), (1, 1), (3, 2), (0, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (3, 2), (1, 1), (2, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 2), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 2), (0, 1), (2, 1), (2, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 2), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled65 : Vector Nat 10 := #v[0, 0, 20, 20, 21, 21, 13, 13, 4, 4]
private def vertices65 : Vector code65.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code65.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code65.extra 5))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code65.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code65.extra 6))⟩]
private def edges65 : List (code65.Vertex × code65.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inl 5), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code65.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code65.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code65.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code65.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code65.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code65.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code65.extra 6))⟩), (Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code65.extra 6))⟩, Sum.inl 5)]

private theorem bfsRaw65 : bfsCheck 10 (adjData adj65) (witnessData witness65) = true :=
  Eq.refl true
private theorem scoresRaw65 : scoresCheck 10 2 (witnessData witness65) scaled65.toList = true :=
  Eq.refl true
private theorem marginRaw65 : marginCheck 10 (adjData adj65) scaled65.toList = true :=
  Eq.refl true
private theorem increasingRaw65 : increasing (vertices65.toList.map (vertexKey code65)) = true :=
  Eq.refl true
private theorem edgesRaw65 : ((orderedEdges code65) == edges65) = true :=
  Eq.refl true
private theorem adjRaw65 :
    ((predecessorsFrom code65 vertices65 edges65).toList == adj65.toList) = true :=
  Eq.refl true

private theorem adjChecked65 :
    (letI := codeOrder code65; indexedPredecessors code65.graph) = adj65 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code65 vertices65 increasingRaw65,
    beq_iff_eq.mp edgesRaw65]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw65)

private theorem strict65 :
    4 * codeD code65 < (Fintype.card code65.Vertex - 6) * codeC code65 :=
  MostafaFinal.strict_of_compact code65 adj65 witness65 scaled65 2
    adjChecked65.symm bfsRaw65 scoresRaw65 marginRaw65

private theorem decoded65 : decodeKey 6 [32, 304, 576, 592, 833, 849, 1106] = some code65 := by
  have hserial : serialCode code65 = [32, 304, 576, 592, 833, 849, 1106] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code65 (by decide) (by decide +kernel)

private def code66 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[0, 0, 0, 0, 1, 2, 1].get⟩
private def adj66 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 5], [1, 6, 7], [2, 6, 9], [2, 8, 9], [3, 4], [3, 8], [5, 7], [4, 5]]
private def witness66 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (5, 1), (1, 1), (4, 1), (2, 1), (2, 1), (3, 1), (4, 1), (3, 1), (3, 2)], #v[(5, 1), (0, 1), (4, 1), (1, 1), (3, 1), (4, 1), (2, 1), (2, 1), (3, 1), (4, 1)], #v[(1, 1), (4, 1), (0, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (2, 1), (2, 2)], #v[(4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 2), (1, 1), (3, 1), (3, 2), (1, 1)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (2, 2), (0, 1), (3, 2), (2, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 2), (0, 1), (2, 1), (3, 1), (2, 1)], #v[(4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (3, 2), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1)], #v[(3, 2), (4, 1), (2, 2), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (2, 1), (0, 1)]]
private def scaled66 : Vector Nat 10 := #v[0, 0, 19, 22, 22, 16, 18, 10, 12, 3]
private def vertices66 : Vector code66.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code66.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code66.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code66.extra 5))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code66.extra 6))⟩]
private def edges66 : List (code66.Vertex × code66.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inl 5), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code66.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code66.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code66.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code66.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code66.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code66.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code66.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code66.extra 6))⟩, Sum.inl 5)]

private theorem bfsRaw66 : bfsCheck 10 (adjData adj66) (witnessData witness66) = true :=
  Eq.refl true
private theorem scoresRaw66 : scoresCheck 10 2 (witnessData witness66) scaled66.toList = true :=
  Eq.refl true
private theorem marginRaw66 : marginCheck 10 (adjData adj66) scaled66.toList = true :=
  Eq.refl true
private theorem increasingRaw66 : increasing (vertices66.toList.map (vertexKey code66)) = true :=
  Eq.refl true
private theorem edgesRaw66 : ((orderedEdges code66) == edges66) = true :=
  Eq.refl true
private theorem adjRaw66 :
    ((predecessorsFrom code66 vertices66 edges66).toList == adj66.toList) = true :=
  Eq.refl true

private theorem adjChecked66 :
    (letI := codeOrder code66; indexedPredecessors code66.graph) = adj66 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code66 vertices66 increasingRaw66,
    beq_iff_eq.mp edgesRaw66]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw66)

private theorem strict66 :
    4 * codeD code66 < (Fintype.card code66.Vertex - 6) * codeC code66 :=
  MostafaFinal.strict_of_compact code66 adj66 witness66 scaled66 2
    adjChecked66.symm bfsRaw66 scoresRaw66 marginRaw66

private theorem decoded66 : decodeKey 6 [32, 304, 576, 592, 833, 850, 1105] = some code66 := by
  have hserial : serialCode code66 = [32, 304, 576, 592, 833, 850, 1105] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code66 (by decide) (by decide +kernel)

private def code67 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[0, 0, 0, 0, 1, 3, 0].get⟩
private def adj67 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 5], [1, 6, 7], [2, 5, 6], [2, 4, 9], [3, 4], [3, 8], [7, 9], [5, 8]]
private def witness67 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (5, 1), (1, 1), (4, 1), (2, 1), (2, 1), (3, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (0, 1), (4, 1), (1, 1), (3, 1), (4, 1), (2, 1), (2, 1), (3, 1), (4, 1)], #v[(1, 1), (4, 1), (0, 1), (3, 1), (1, 1), (1, 1), (2, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1)], #v[(5, 2), (2, 1), (4, 2), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled67 : Vector Nat 10 := #v[0, 0, 16, 24, 22, 16, 20, 10, 10, 12]
private def vertices67 : Vector code67.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code67.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code67.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code67.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code67.extra 5))⟩]
private def edges67 : List (code67.Vertex × code67.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inl 5), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code67.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code67.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code67.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code67.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code67.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code67.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code67.extra 5))⟩), (Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code67.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inl 5)]

private theorem bfsRaw67 : bfsCheck 10 (adjData adj67) (witnessData witness67) = true :=
  Eq.refl true
private theorem scoresRaw67 : scoresCheck 10 2 (witnessData witness67) scaled67.toList = true :=
  Eq.refl true
private theorem marginRaw67 : marginCheck 10 (adjData adj67) scaled67.toList = true :=
  Eq.refl true
private theorem increasingRaw67 : increasing (vertices67.toList.map (vertexKey code67)) = true :=
  Eq.refl true
private theorem edgesRaw67 : ((orderedEdges code67) == edges67) = true :=
  Eq.refl true
private theorem adjRaw67 :
    ((predecessorsFrom code67 vertices67 edges67).toList == adj67.toList) = true :=
  Eq.refl true

private theorem adjChecked67 :
    (letI := codeOrder code67; indexedPredecessors code67.graph) = adj67 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code67 vertices67 increasingRaw67,
    beq_iff_eq.mp edgesRaw67]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw67)

private theorem strict67 :
    4 * codeD code67 < (Fintype.card code67.Vertex - 6) * codeC code67 :=
  MostafaFinal.strict_of_compact code67 adj67 witness67 scaled67 2
    adjChecked67.symm bfsRaw67 scoresRaw67 marginRaw67

private theorem decoded67 : decodeKey 6 [32, 304, 576, 592, 833, 851, 1104] = some code67 := by
  have hserial : serialCode code67 = [32, 304, 576, 592, 833, 851, 1104] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code67 (by decide) (by decide +kernel)

private def code68 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[0, 0, 0, 0, 2, 2, 0].get⟩
private def adj68 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 5], [1, 6, 8], [2, 5, 7], [2, 4, 9], [3, 7], [4, 6], [3, 9], [5, 8]]
private def witness68 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (6, 2), (1, 1), (5, 2), (2, 1), (2, 1), (4, 1), (3, 1), (4, 1), (3, 1)], #v[(6, 2), (0, 1), (5, 2), (1, 1), (4, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1)], #v[(1, 1), (5, 2), (0, 1), (4, 2), (1, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1)], #v[(5, 2), (1, 1), (4, 2), (0, 1), (3, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1)], #v[(4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (3, 1), (3, 1), (1, 1), (0, 1)]]
private def scaled68 : Vector Nat 10 := #v[0, 0, 16, 22, 18, 18, 14, 16, 14, 16]
private def vertices68 : Vector code68.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code68.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code68.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code68.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code68.extra 5))⟩]
private def edges68 : List (code68.Vertex × code68.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inl 5), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code68.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code68.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code68.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code68.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code68.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code68.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code68.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code68.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inl 5)]

private theorem bfsRaw68 : bfsCheck 10 (adjData adj68) (witnessData witness68) = true :=
  Eq.refl true
private theorem scoresRaw68 : scoresCheck 10 2 (witnessData witness68) scaled68.toList = true :=
  Eq.refl true
private theorem marginRaw68 : marginCheck 10 (adjData adj68) scaled68.toList = true :=
  Eq.refl true
private theorem increasingRaw68 : increasing (vertices68.toList.map (vertexKey code68)) = true :=
  Eq.refl true
private theorem edgesRaw68 : ((orderedEdges code68) == edges68) = true :=
  Eq.refl true
private theorem adjRaw68 :
    ((predecessorsFrom code68 vertices68 edges68).toList == adj68.toList) = true :=
  Eq.refl true

private theorem adjChecked68 :
    (letI := codeOrder code68; indexedPredecessors code68.graph) = adj68 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code68 vertices68 increasingRaw68,
    beq_iff_eq.mp edgesRaw68]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw68)

private theorem strict68 :
    4 * codeD code68 < (Fintype.card code68.Vertex - 6) * codeC code68 :=
  MostafaFinal.strict_of_compact code68 adj68 witness68 scaled68 2
    adjChecked68.symm bfsRaw68 scoresRaw68 marginRaw68

private theorem decoded68 : decodeKey 6 [32, 304, 576, 592, 834, 850, 1104] = some code68 := by
  have hserial : serialCode code68 = [32, 304, 576, 592, 834, 850, 1104] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code68 (by decide) (by decide +kernel)

private def code69 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[0, 0, 0, 1, 0, 1, 2].get⟩
private def adj69 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 6], [1, 4, 7], [2, 3, 8], [6, 7, 9], [2, 5], [3, 5], [4, 9], [5, 8]]
private def witness69 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 2), (3, 1), (4, 2)], #v[(4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (2, 1), (3, 1), (4, 2)], #v[(1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 2), (2, 1), (3, 2)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (1, 1), (2, 1), (3, 2)], #v[(2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 3), (2, 1), (2, 1), (1, 1), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (3, 3), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(2, 1), (4, 2), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 2), (2, 1), (3, 2), (1, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 2), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 2), (3, 2), (0, 1), (1, 1)], #v[(4, 2), (4, 2), (3, 2), (3, 2), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled69 : Vector Nat 10 := #v[0, 0, 65, 65, 78, 48, 26, 26, 20, 14]
private def vertices69 : Vector code69.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code69.extra 3))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code69.extra 5))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code69.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code69.extra 6))⟩]
private def edges69 : List (code69.Vertex × code69.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code69.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code69.extra 3))⟩, Sum.inl 5), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code69.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code69.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code69.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code69.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code69.extra 6))⟩), (Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code69.extra 6))⟩, Sum.inl 5)]

private theorem bfsRaw69 : bfsCheck 10 (adjData adj69) (witnessData witness69) = true :=
  Eq.refl true
private theorem scoresRaw69 : scoresCheck 10 6 (witnessData witness69) scaled69.toList = true :=
  Eq.refl true
private theorem marginRaw69 : marginCheck 10 (adjData adj69) scaled69.toList = true :=
  Eq.refl true
private theorem increasingRaw69 : increasing (vertices69.toList.map (vertexKey code69)) = true :=
  Eq.refl true
private theorem edgesRaw69 : ((orderedEdges code69) == edges69) = true :=
  Eq.refl true
private theorem adjRaw69 :
    ((predecessorsFrom code69 vertices69 edges69).toList == adj69.toList) = true :=
  Eq.refl true

private theorem adjChecked69 :
    (letI := codeOrder code69; indexedPredecessors code69.graph) = adj69 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code69 vertices69 increasingRaw69,
    beq_iff_eq.mp edgesRaw69]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw69)

private theorem strict69 :
    4 * codeD code69 < (Fintype.card code69.Vertex - 6) * codeC code69 :=
  MostafaFinal.strict_of_compact code69 adj69 witness69 scaled69 6
    adjChecked69.symm bfsRaw69 scoresRaw69 marginRaw69

private theorem decoded69 : decodeKey 6 [32, 304, 576, 593, 832, 849, 1106] = some code69 := by
  have hserial : serialCode code69 = [32, 304, 576, 593, 832, 849, 1106] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code69 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [32, 304, 576, 592, 833, 849, 1106],
  [32, 304, 576, 592, 833, 850, 1105],
  [32, 304, 576, 592, 833, 851, 1104],
  [32, 304, 576, 592, 834, 850, 1104],
  [32, 304, 576, 593, 832, 849, 1106]
]

theorem all_strict : MostafaFinal.ScoresOn 6 keys := by
  have decoded : keys.filterMap (decodeKey 6) = [code65, code66, code67, code68, code69] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded65, decoded66, decoded67, decoded68, decoded69]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict65
  · exact strict66
  · exact strict67
  · exact strict68
  · exact strict69

end ScoreK6From0065To0070
