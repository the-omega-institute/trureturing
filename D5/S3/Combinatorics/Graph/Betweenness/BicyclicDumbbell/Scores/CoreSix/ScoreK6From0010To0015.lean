/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreSix/ScoreK6From0010To0015
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/MostafaOrbitScoresK6
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Certify strict native score inequalities for five six-core representatives. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.NormalizedMargin

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics
open MostafaIndexedAdjacency MostafaCompact
set_option maxRecDepth 40000
set_option maxHeartbeats 0

namespace ScoreK6From0010To0015

private def code10 : Code 6 7 := ⟨#v[0, 1, 2, 3, 3, 4, 4].get, #v[2, 2, 3, 4, 5, 5, 5].get, #v[0, 0, 1, 0, 0, 1, 2].get⟩

private def adj10 : Vector (List (Fin 10)) 10 := #v[[2], [2], [0, 1, 6], [4, 5, 6], [3, 7, 8], [3, 7, 9], [2, 3], [4, 5], [4, 9], [5, 8]]

private def witness10 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (2, 1), (5, 2), (5, 1), (5, 1)], #v[(2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (2, 1), (5, 2), (5, 1), (5, 1)], #v[(1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (1, 1), (4, 2), (4, 1), (4, 1)], #v[(3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 2), (2, 1), (2, 1)], #v[(4, 1), (4, 1), (3, 1), (1, 1), (0, 1), (2, 2), (2, 1), (1, 1), (1, 1), (2, 1)], #v[(4, 1), (4, 1), (3, 1), (1, 1), (2, 2), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 2), (3, 1), (3, 1)], #v[(5, 2), (5, 2), (4, 2), (2, 2), (1, 1), (1, 1), (3, 2), (0, 1), (2, 1), (2, 1)], #v[(5, 1), (5, 1), (4, 1), (2, 1), (1, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(5, 1), (5, 1), (4, 1), (2, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled10 : Vector Nat 10 := #v[0, 0, 30, 41, 17, 17, 36, 1, 2, 2]

private def vertices10 : Vector code10.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code10.extra 2))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code10.extra 5))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code10.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code10.extra 6))⟩]

private def edges10 : List (code10.Vertex × code10.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code10.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code10.extra 2))⟩, Sum.inl 3), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code10.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code10.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code10.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code10.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code10.extra 6))⟩), (Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code10.extra 6))⟩, Sum.inl 5)]

private def code11 : Code 6 7 := ⟨#v[0, 1, 2, 3, 3, 4, 4].get, #v[2, 2, 3, 4, 5, 5, 5].get, #v[0, 0, 1, 0, 1, 0, 2].get⟩

private def adj11 : Vector (List (Fin 10)) 10 := #v[[2], [2], [0, 1, 6], [4, 6, 7], [3, 5, 8], [4, 7, 9], [2, 3], [3, 5], [4, 9], [5, 8]]

private def witness11 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 2), (2, 1), (4, 1), (5, 1), (6, 3)], #v[(2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (2, 1), (4, 1), (5, 1), (6, 3)], #v[(1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (1, 1), (3, 1), (4, 1), (5, 3)], #v[(3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2), (1, 1), (1, 1), (2, 1), (3, 3)], #v[(4, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (2, 2), (1, 1), (2, 2)], #v[(5, 2), (5, 2), (4, 2), (2, 2), (1, 1), (0, 1), (3, 2), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (0, 1), (2, 1), (3, 1), (4, 3)], #v[(4, 1), (4, 1), (3, 1), (1, 1), (2, 2), (1, 1), (2, 1), (0, 1), (3, 3), (2, 1)], #v[(5, 1), (5, 1), (4, 1), (2, 1), (1, 1), (2, 2), (3, 1), (3, 3), (0, 1), (1, 1)], #v[(6, 3), (6, 3), (5, 3), (3, 3), (2, 2), (1, 1), (4, 3), (2, 1), (1, 1), (0, 1)]]

private def scaled11 : Vector Nat 10 := #v[0, 0, 90, 125, 72, 36, 108, 25, 13, 5]

private def vertices11 : Vector code11.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code11.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code11.extra 4))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code11.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code11.extra 6))⟩]

private def edges11 : List (code11.Vertex × code11.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code11.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code11.extra 2))⟩, Sum.inl 3), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code11.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code11.extra 4))⟩, Sum.inl 5), (Sum.inl 4, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code11.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code11.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code11.extra 6))⟩), (Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code11.extra 6))⟩, Sum.inl 5)]

private def code12 : Code 6 7 := ⟨#v[0, 1, 2, 3, 3, 4, 4].get, #v[2, 2, 3, 4, 5, 5, 5].get, #v[0, 0, 1, 0, 1, 1, 1].get⟩

private def adj12 : Vector (List (Fin 10)) 10 := #v[[2], [2], [0, 1, 6], [4, 6, 7], [3, 8, 9], [7, 8, 9], [2, 3], [3, 5], [4, 5], [4, 5]]

private def witness12 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 1), (2, 1), (4, 1), (5, 1), (5, 1)], #v[(2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (2, 1), (4, 1), (5, 1), (5, 1)], #v[(1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (1, 1), (3, 1), (4, 1), (4, 1)], #v[(3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1)], #v[(4, 1), (4, 1), (3, 1), (1, 1), (0, 1), (2, 2), (2, 1), (2, 1), (1, 1), (1, 1)], #v[(5, 1), (5, 1), (4, 1), (2, 1), (2, 2), (0, 1), (3, 1), (1, 1), (1, 1), (1, 1)], #v[(2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (0, 1), (2, 1), (3, 1), (3, 1)], #v[(4, 1), (4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(5, 1), (5, 1), (4, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 2)], #v[(5, 1), (5, 1), (4, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (2, 2), (0, 1)]]

private def scaled12 : Vector Nat 10 := #v[0, 0, 30, 42, 21, 5, 36, 10, 1, 1]

private def vertices12 : Vector code12.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code12.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code12.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code12.extra 5))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code12.extra 6))⟩]

private def edges12 : List (code12.Vertex × code12.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code12.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code12.extra 2))⟩, Sum.inl 3), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code12.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code12.extra 4))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code12.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code12.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code12.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code12.extra 6))⟩, Sum.inl 5)]

private def code13 : Code 6 7 := ⟨#v[0, 1, 2, 3, 3, 4, 4].get, #v[2, 2, 3, 4, 5, 5, 5].get, #v[0, 0, 2, 0, 0, 0, 2].get⟩

private def adj13 : Vector (List (Fin 10)) 10 := #v[[2], [2], [0, 1, 6], [4, 5, 7], [3, 5, 8], [3, 4, 9], [2, 7], [3, 6], [4, 9], [5, 8]]

private def witness13 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (2, 1), (3, 1), (6, 1), (6, 1)], #v[(2, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (2, 1), (3, 1), (6, 1), (6, 1)], #v[(1, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (1, 1), (2, 1), (5, 1), (5, 1)], #v[(4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(5, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 2)], #v[(5, 1), (5, 1), (4, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 2), (1, 1)], #v[(2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (4, 1), (4, 1)], #v[(3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1)], #v[(6, 1), (6, 1), (5, 1), (2, 1), (1, 1), (2, 2), (4, 1), (3, 1), (0, 1), (1, 1)], #v[(6, 1), (6, 1), (5, 1), (2, 1), (2, 2), (1, 1), (4, 1), (3, 1), (1, 1), (0, 1)]]

private def scaled13 : Vector Nat 10 := #v[0, 0, 30, 40, 13, 13, 36, 40, 1, 1]

private def vertices13 : Vector code13.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code13.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code13.extra 2))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code13.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code13.extra 6))⟩]

private def edges13 : List (code13.Vertex × code13.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code13.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code13.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code13.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code13.extra 2))⟩, Sum.inl 3), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code13.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code13.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code13.extra 6))⟩), (Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code13.extra 6))⟩, Sum.inl 5)]

private def code14 : Code 6 7 := ⟨#v[0, 1, 2, 3, 3, 4, 4].get, #v[2, 2, 3, 4, 5, 5, 5].get, #v[0, 0, 2, 0, 0, 1, 1].get⟩

private def adj14 : Vector (List (Fin 10)) 10 := #v[[2], [2], [0, 1, 6], [4, 5, 7], [3, 8, 9], [3, 8, 9], [2, 7], [3, 6], [4, 5], [4, 5]]

private def witness14 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (2, 1), (3, 1), (6, 2), (6, 2)], #v[(2, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (2, 1), (3, 1), (6, 2), (6, 2)], #v[(1, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (1, 1), (2, 1), (5, 2), (5, 2)], #v[(4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 2), (2, 2)], #v[(5, 1), (5, 1), (4, 1), (1, 1), (0, 1), (2, 3), (3, 1), (2, 1), (1, 1), (1, 1)], #v[(5, 1), (5, 1), (4, 1), (1, 1), (2, 3), (0, 1), (3, 1), (2, 1), (1, 1), (1, 1)], #v[(2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (4, 2), (4, 2)], #v[(3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 2), (3, 2)], #v[(6, 2), (6, 2), (5, 2), (2, 2), (1, 1), (1, 1), (4, 2), (3, 2), (0, 1), (2, 2)], #v[(6, 2), (6, 2), (5, 2), (2, 2), (1, 1), (1, 1), (4, 2), (3, 2), (2, 2), (0, 1)]]

private def scaled14 : Vector Nat 10 := #v[0, 0, 90, 122, 39, 39, 108, 120, 2, 2]

private def vertices14 : Vector code14.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code14.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code14.extra 2))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code14.extra 5))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code14.extra 6))⟩]

private def edges14 : List (code14.Vertex × code14.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code14.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code14.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code14.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code14.extra 2))⟩, Sum.inl 3), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code14.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code14.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code14.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code14.extra 6))⟩, Sum.inl 5)]

def keys : List (List Nat) := [
  [32, 288, 561, 832, 848, 1105, 1106],
  [32, 288, 561, 832, 849, 1104, 1106],
  [32, 288, 561, 832, 849, 1105, 1105],
  [32, 288, 562, 832, 848, 1104, 1106],
  [32, 288, 562, 832, 848, 1105, 1105]
]

macro "mostafaReplayScoreK6From0010To0015" : term =>
  `(show MostafaFinal.ScoresOn 6 keys from
      MostafaFourCore.scoresOn_cons_of_compact code10 adj10 witness10 scaled10 2 vertices10 edges10 [32, 288, 561, 832, 848, 1105, 1106]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code11 adj11 witness11 scaled11 6 vertices11 edges11 [32, 288, 561, 832, 849, 1104, 1106]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code12 adj12 witness12 scaled12 2 vertices12 edges12 [32, 288, 561, 832, 849, 1105, 1105]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code13 adj13 witness13 scaled13 2 vertices13 edges13 [32, 288, 562, 832, 848, 1104, 1106]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code14 adj14 witness14 scaled14 6 vertices14 edges14 [32, 288, 562, 832, 848, 1105, 1105]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 6))

end ScoreK6From0010To0015
