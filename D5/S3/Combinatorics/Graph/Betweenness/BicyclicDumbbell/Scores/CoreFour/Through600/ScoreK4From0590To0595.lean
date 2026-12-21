/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through600/ScoreK4From0590To0595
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

namespace ScoreK4From0590To0595

private def code590 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[1, 0, 1, 5, 3].get⟩
private def adj590 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 3, 5], [2, 6, 10], [5, 11, 13], [2, 4], [3, 7], [6, 8], [7, 9], [8, 10], [3, 9], [4, 12], [11, 13], [4, 12]]
private def witness590 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2), (6, 1), (7, 2), (6, 1)], #v[(6, 2), (5, 2), (4, 2), (3, 2), (6, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (7, 2), (8, 4), (7, 2)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (0, 1), (1, 1), (2, 2)], #v[(6, 2), (5, 2), (4, 2), (5, 2), (2, 2), (3, 2), (6, 2), (7, 2), (8, 4), (7, 2), (6, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled590 : Vector Nat 14 := #v[0, 48, 208, 168, 122, 144, 56, 24, 8, 24, 56, 22, 2, 22]
private def vertices590 : Vector code590.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code590.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code590.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code590.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code590.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code590.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code590.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code590.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code590.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code590.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code590.extra 4))⟩]
private def edges590 : List (code590.Vertex × code590.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code590.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code590.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code590.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code590.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code590.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code590.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code590.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code590.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code590.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code590.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code590.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code590.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code590.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code590.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code590.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code590.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code590.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code590.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code590.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code590.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw590 : bfsCheck 14 (adjData adj590) (witnessData witness590) = true :=
  Eq.refl true
private theorem scoresRaw590 : scoresCheck 14 4 (witnessData witness590) scaled590.toList = true :=
  Eq.refl true
private theorem marginRaw590 : marginCheck 14 (adjData adj590) scaled590.toList = true :=
  Eq.refl true
private theorem increasingRaw590 : increasing (vertices590.toList.map (vertexKey code590)) = true :=
  Eq.refl true
private theorem edgesRaw590 : ((orderedEdges code590) == edges590) = true :=
  Eq.refl true
private theorem adjRaw590 :
    ((predecessorsFrom code590 vertices590 edges590).toList == adj590.toList) = true :=
  Eq.refl true

private theorem adjChecked590 :
    (letI := codeOrder code590; indexedPredecessors code590.graph) = adj590 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code590 vertices590 increasingRaw590,
    beq_iff_eq.mp edgesRaw590]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw590)

private theorem strict590 :
    4 * codeD code590 < (Fintype.card code590.Vertex - 6) * codeC code590 :=
  MostafaFinal.strict_of_compact code590 adj590 witness590 scaled590 4
    adjChecked590.symm bfsRaw590 scoresRaw590 marginRaw590

private theorem decoded590 : decodeKey 4 [17, 288, 305, 549, 819] = some code590 := by
  have hserial : serialCode code590 = [17, 288, 305, 549, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code590 (by decide) (by decide +kernel)

private def code591 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[1, 0, 2, 3, 4].get⟩
private def adj591 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 3, 5], [2, 7, 9], [6, 10, 13], [2, 6], [4, 5], [3, 8], [7, 9], [3, 8], [4, 11], [10, 12], [11, 13], [4, 12]]
private def witness591 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (3, 1), (4, 1), (4, 1), (5, 2), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 2), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 2), (1, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (0, 1), (2, 1), (1, 1), (5, 1), (6, 2), (5, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (5, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 2), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(5, 2), (4, 2), (3, 2), (2, 2), (6, 2), (4, 2), (5, 2), (1, 1), (0, 1), (1, 1), (7, 2), (8, 2), (8, 2), (7, 2)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (5, 1), (3, 1), (4, 1), (2, 2), (1, 1), (0, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 1), (1, 1), (3, 1), (2, 1), (6, 1), (7, 2), (6, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (6, 1), (2, 1), (4, 1), (3, 1), (7, 1), (8, 2), (7, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (6, 1), (2, 1), (4, 1), (3, 1), (7, 1), (8, 2), (7, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 1), (1, 1), (3, 1), (2, 1), (6, 1), (7, 2), (6, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled591 : Vector Nat 14 := #v[0, 24, 100, 61, 74, 84, 80, 11, 1, 11, 20, 2, 2, 20]
private def vertices591 : Vector code591.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code591.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code591.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code591.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code591.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code591.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code591.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code591.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code591.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code591.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code591.extra 4))⟩]
private def edges591 : List (code591.Vertex × code591.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code591.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code591.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code591.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code591.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code591.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code591.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code591.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code591.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code591.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code591.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code591.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code591.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code591.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code591.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code591.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code591.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code591.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code591.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code591.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code591.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw591 : bfsCheck 14 (adjData adj591) (witnessData witness591) = true :=
  Eq.refl true
private theorem scoresRaw591 : scoresCheck 14 2 (witnessData witness591) scaled591.toList = true :=
  Eq.refl true
private theorem marginRaw591 : marginCheck 14 (adjData adj591) scaled591.toList = true :=
  Eq.refl true
private theorem increasingRaw591 : increasing (vertices591.toList.map (vertexKey code591)) = true :=
  Eq.refl true
private theorem edgesRaw591 : ((orderedEdges code591) == edges591) = true :=
  Eq.refl true
private theorem adjRaw591 :
    ((predecessorsFrom code591 vertices591 edges591).toList == adj591.toList) = true :=
  Eq.refl true

private theorem adjChecked591 :
    (letI := codeOrder code591; indexedPredecessors code591.graph) = adj591 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code591 vertices591 increasingRaw591,
    beq_iff_eq.mp edgesRaw591]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw591)

private theorem strict591 :
    4 * codeD code591 < (Fintype.card code591.Vertex - 6) * codeC code591 :=
  MostafaFinal.strict_of_compact code591 adj591 witness591 scaled591 2
    adjChecked591.symm bfsRaw591 scoresRaw591 marginRaw591

private theorem decoded591 : decodeKey 4 [17, 288, 306, 547, 820] = some code591 := by
  have hserial : serialCode code591 = [17, 288, 306, 547, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code591 (by decide) (by decide +kernel)

private def code592 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[1, 0, 2, 4, 3].get⟩
private def adj592 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 3, 5], [2, 7, 10], [6, 11, 13], [2, 6], [4, 5], [3, 8], [7, 9], [8, 10], [3, 9], [4, 12], [11, 13], [4, 12]]
private def witness592 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (3, 1), (4, 1), (4, 1), (5, 1), (5, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (0, 1), (2, 1), (1, 1), (5, 1), (6, 1), (6, 1), (5, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (1, 1), (0, 1), (4, 1), (5, 1), (5, 1), (4, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (5, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (2, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (6, 1), (4, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (7, 1), (8, 2), (7, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (6, 1), (4, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (7, 1), (8, 2), (7, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (5, 1), (3, 1), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1), (6, 1), (7, 2), (6, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 1), (1, 1), (3, 1), (2, 1), (6, 1), (7, 1), (7, 1), (6, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (5, 2), (6, 2), (2, 2), (4, 2), (3, 2), (7, 2), (8, 2), (8, 2), (7, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 1), (1, 1), (3, 1), (2, 1), (6, 1), (7, 1), (7, 1), (6, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled592 : Vector Nat 14 := #v[0, 24, 104, 74, 61, 80, 72, 20, 2, 2, 20, 11, 1, 11]
private def vertices592 : Vector code592.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code592.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code592.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code592.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code592.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code592.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code592.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code592.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code592.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code592.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code592.extra 4))⟩]
private def edges592 : List (code592.Vertex × code592.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code592.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code592.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code592.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code592.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code592.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code592.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code592.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code592.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code592.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code592.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code592.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code592.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code592.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code592.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code592.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code592.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code592.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code592.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code592.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code592.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw592 : bfsCheck 14 (adjData adj592) (witnessData witness592) = true :=
  Eq.refl true
private theorem scoresRaw592 : scoresCheck 14 2 (witnessData witness592) scaled592.toList = true :=
  Eq.refl true
private theorem marginRaw592 : marginCheck 14 (adjData adj592) scaled592.toList = true :=
  Eq.refl true
private theorem increasingRaw592 : increasing (vertices592.toList.map (vertexKey code592)) = true :=
  Eq.refl true
private theorem edgesRaw592 : ((orderedEdges code592) == edges592) = true :=
  Eq.refl true
private theorem adjRaw592 :
    ((predecessorsFrom code592 vertices592 edges592).toList == adj592.toList) = true :=
  Eq.refl true

private theorem adjChecked592 :
    (letI := codeOrder code592; indexedPredecessors code592.graph) = adj592 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code592 vertices592 increasingRaw592,
    beq_iff_eq.mp edgesRaw592]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw592)

private theorem strict592 :
    4 * codeD code592 < (Fintype.card code592.Vertex - 6) * codeC code592 :=
  MostafaFinal.strict_of_compact code592 adj592 witness592 scaled592 2
    adjChecked592.symm bfsRaw592 scoresRaw592 marginRaw592

private theorem decoded592 : decodeKey 4 [17, 288, 306, 548, 819] = some code592 := by
  have hserial : serialCode code592 = [17, 288, 306, 548, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code592 (by decide) (by decide +kernel)

private def code593 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[1, 0, 3, 3, 3].get⟩
private def adj593 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 3, 5], [2, 8, 10], [7, 11, 13], [2, 6], [5, 7], [4, 6], [3, 9], [8, 10], [3, 9], [4, 12], [11, 13], [4, 12]]
private def witness593 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (6, 1), (3, 1), (4, 1), (5, 1), (4, 1), (5, 2), (4, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 2), (3, 1), (6, 1), (7, 2), (6, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 2), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (5, 1), (2, 1), (3, 1), (4, 1), (1, 1), (2, 2), (1, 1), (6, 1), (7, 2), (6, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 1), (0, 1), (3, 1), (2, 1), (1, 1), (6, 1), (7, 2), (6, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (1, 1), (0, 1), (5, 1), (6, 2), (5, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (6, 1), (3, 1), (4, 1), (5, 1), (0, 1), (1, 1), (2, 2), (7, 1), (8, 2), (7, 1)], #v[(5, 2), (4, 2), (3, 2), (2, 2), (7, 2), (4, 2), (5, 2), (6, 2), (1, 1), (0, 1), (1, 1), (8, 2), (9, 4), (8, 2)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (6, 1), (3, 1), (4, 1), (5, 1), (2, 2), (1, 1), (0, 1), (7, 1), (8, 2), (7, 1)], #v[(7, 1), (6, 1), (5, 1), (6, 1), (1, 1), (4, 1), (3, 1), (2, 1), (7, 1), (8, 2), (7, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 2), (7, 2), (6, 2), (7, 2), (2, 2), (5, 2), (4, 2), (3, 2), (8, 2), (9, 4), (8, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (5, 1), (6, 1), (1, 1), (4, 1), (3, 1), (2, 1), (7, 1), (8, 2), (7, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled593 : Vector Nat 14 := #v[0, 48, 200, 122, 122, 168, 160, 144, 22, 2, 22, 22, 2, 22]
private def vertices593 : Vector code593.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code593.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code593.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code593.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code593.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code593.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code593.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code593.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code593.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code593.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code593.extra 4))⟩]
private def edges593 : List (code593.Vertex × code593.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code593.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code593.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code593.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code593.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code593.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code593.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code593.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code593.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code593.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code593.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code593.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code593.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code593.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code593.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code593.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code593.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code593.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code593.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code593.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code593.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw593 : bfsCheck 14 (adjData adj593) (witnessData witness593) = true :=
  Eq.refl true
private theorem scoresRaw593 : scoresCheck 14 4 (witnessData witness593) scaled593.toList = true :=
  Eq.refl true
private theorem marginRaw593 : marginCheck 14 (adjData adj593) scaled593.toList = true :=
  Eq.refl true
private theorem increasingRaw593 : increasing (vertices593.toList.map (vertexKey code593)) = true :=
  Eq.refl true
private theorem edgesRaw593 : ((orderedEdges code593) == edges593) = true :=
  Eq.refl true
private theorem adjRaw593 :
    ((predecessorsFrom code593 vertices593 edges593).toList == adj593.toList) = true :=
  Eq.refl true

private theorem adjChecked593 :
    (letI := codeOrder code593; indexedPredecessors code593.graph) = adj593 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code593 vertices593 increasingRaw593,
    beq_iff_eq.mp edgesRaw593]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw593)

private theorem strict593 :
    4 * codeD code593 < (Fintype.card code593.Vertex - 6) * codeC code593 :=
  MostafaFinal.strict_of_compact code593 adj593 witness593 scaled593 4
    adjChecked593.symm bfsRaw593 scoresRaw593 marginRaw593

private theorem decoded593 : decodeKey 4 [17, 288, 307, 547, 819] = some code593 := by
  have hserial : serialCode code593 = [17, 288, 307, 547, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code593 (by decide) (by decide +kernel)

private def code594 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[1, 1, 1, 3, 4].get⟩
private def adj594 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 4, 6], [4, 7, 9], [2, 3], [6, 10, 13], [2, 5], [3, 8], [7, 9], [3, 8], [5, 11], [10, 12], [11, 13], [5, 12]]
private def witness594 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (4, 1), (3, 1), (5, 1), (6, 2), (5, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (4, 1), (3, 1), (1, 1), (2, 2), (1, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (5, 1), (6, 2), (5, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (5, 1), (4, 1), (0, 1), (1, 1), (2, 2), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 2), (3, 2), (6, 2), (5, 2), (1, 1), (0, 1), (1, 1), (7, 2), (8, 2), (8, 2), (7, 2)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (5, 1), (4, 1), (2, 2), (1, 1), (0, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(5, 1), (4, 1), (3, 1), (5, 1), (4, 1), (1, 1), (2, 1), (6, 1), (7, 2), (6, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (6, 1), (5, 1), (2, 1), (3, 1), (7, 1), (8, 2), (7, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (6, 1), (5, 1), (2, 1), (3, 1), (7, 1), (8, 2), (7, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (5, 1), (4, 1), (1, 1), (2, 1), (6, 1), (7, 2), (6, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled594 : Vector Nat 14 := #v[0, 24, 104, 61, 72, 74, 80, 11, 1, 11, 20, 2, 2, 20]
private def vertices594 : Vector code594.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code594.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code594.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code594.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code594.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code594.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code594.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code594.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code594.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code594.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code594.extra 4))⟩]
private def edges594 : List (code594.Vertex × code594.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code594.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code594.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code594.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code594.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code594.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code594.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code594.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code594.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code594.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code594.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code594.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code594.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code594.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code594.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code594.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code594.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code594.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code594.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code594.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code594.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw594 : bfsCheck 14 (adjData adj594) (witnessData witness594) = true :=
  Eq.refl true
private theorem scoresRaw594 : scoresCheck 14 2 (witnessData witness594) scaled594.toList = true :=
  Eq.refl true
private theorem marginRaw594 : marginCheck 14 (adjData adj594) scaled594.toList = true :=
  Eq.refl true
private theorem increasingRaw594 : increasing (vertices594.toList.map (vertexKey code594)) = true :=
  Eq.refl true
private theorem edgesRaw594 : ((orderedEdges code594) == edges594) = true :=
  Eq.refl true
private theorem adjRaw594 :
    ((predecessorsFrom code594 vertices594 edges594).toList == adj594.toList) = true :=
  Eq.refl true

private theorem adjChecked594 :
    (letI := codeOrder code594; indexedPredecessors code594.graph) = adj594 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code594 vertices594 increasingRaw594,
    beq_iff_eq.mp edgesRaw594]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw594)

private theorem strict594 :
    4 * codeD code594 < (Fintype.card code594.Vertex - 6) * codeC code594 :=
  MostafaFinal.strict_of_compact code594 adj594 witness594 scaled594 2
    adjChecked594.symm bfsRaw594 scoresRaw594 marginRaw594

private theorem decoded594 : decodeKey 4 [17, 289, 305, 547, 820] = some code594 := by
  have hserial : serialCode code594 = [17, 289, 305, 547, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code594 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [17, 288, 305, 549, 819],
  [17, 288, 306, 547, 820],
  [17, 288, 306, 548, 819],
  [17, 288, 307, 547, 819],
  [17, 289, 305, 547, 820]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code590, code591, code592, code593, code594] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded590, decoded591, decoded592, decoded593, decoded594]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict590
  · exact strict591
  · exact strict592
  · exact strict593
  · exact strict594

end ScoreK4From0590To0595
