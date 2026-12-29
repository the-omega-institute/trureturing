/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreSix/ScoreK6RowsFrom0030To0055
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/MostafaOrbitScoresK6
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Certify strict native score inequalities for 25 six-core representatives. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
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

private def code31 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 4, 4].get, #v[2, 3, 3, 4, 5, 5, 5].get, #v[0, 0, 0, 0, 0, 1, 3].get⟩

private def adj31 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 3, 4], [1, 2, 5], [2, 6, 7], [3, 6, 9], [4, 5], [4, 8], [7, 9], [5, 8]]

private def witness31 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (4, 1)], #v[(3, 1), (0, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(1, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (4, 1), (3, 1), (3, 1), (2, 1), (2, 1), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (3, 2), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled31 : Vector Nat 10 := #v[0, 0, 24, 24, 20, 20, 4, 8, 4, 8]

private def vertices31 : Vector code31.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code31.extra 5))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code31.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code31.extra 6))⟩, Sum.inr ⟨6, (⟨2, by decide⟩ : Fin (code31.extra 6))⟩]

private def edges31 : List (code31.Vertex × code31.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code31.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code31.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code31.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code31.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code31.extra 6))⟩), (Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code31.extra 6))⟩, Sum.inr ⟨6, (⟨2, by decide⟩ : Fin (code31.extra 6))⟩), (Sum.inr ⟨6, (⟨2, by decide⟩ : Fin (code31.extra 6))⟩, Sum.inl 5)]

private def code32 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 4, 4].get, #v[2, 3, 3, 4, 5, 5, 5].get, #v[0, 0, 0, 0, 0, 2, 2].get⟩

private def adj32 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 3, 4], [1, 2, 5], [2, 6, 8], [3, 7, 9], [4, 7], [5, 6], [4, 9], [5, 8]]

private def witness32 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (4, 2), (3, 1), (4, 2)], #v[(3, 1), (0, 1), (2, 1), (1, 1), (3, 1), (2, 1), (4, 2), (3, 1), (4, 2), (3, 1)], #v[(1, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (2, 1), (3, 2), (2, 1), (3, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (1, 1), (3, 2), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 3), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 3), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (4, 2), (2, 1), (3, 2), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(4, 2), (3, 1), (3, 2), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(3, 1), (4, 2), (2, 1), (3, 2), (1, 1), (2, 1), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(4, 2), (3, 1), (3, 2), (2, 1), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled32 : Vector Nat 10 := #v[0, 0, 74, 74, 60, 60, 17, 17, 17, 17]

private def vertices32 : Vector code32.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code32.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code32.extra 5))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code32.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code32.extra 6))⟩]

private def edges32 : List (code32.Vertex × code32.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code32.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code32.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code32.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code32.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code32.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code32.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code32.extra 6))⟩), (Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code32.extra 6))⟩, Sum.inl 5)]

private def code33 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 4, 4].get, #v[2, 3, 3, 4, 5, 5, 5].get, #v[0, 0, 0, 0, 1, 0, 3].get⟩

private def adj33 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 3, 4], [1, 2, 6], [2, 5, 7], [4, 6, 9], [3, 5], [4, 8], [7, 9], [5, 8]]

private def witness33 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (4, 1)], #v[(3, 1), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(1, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (5, 2), (3, 1), (4, 2), (2, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled33 : Vector Nat 10 := #v[0, 0, 26, 20, 26, 20, 10, 8, 2, 6]

private def vertices33 : Vector code33.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code33.extra 4))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code33.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code33.extra 6))⟩, Sum.inr ⟨6, (⟨2, by decide⟩ : Fin (code33.extra 6))⟩]

private def edges33 : List (code33.Vertex × code33.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code33.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code33.extra 4))⟩, Sum.inl 5), (Sum.inl 4, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code33.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code33.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code33.extra 6))⟩), (Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code33.extra 6))⟩, Sum.inr ⟨6, (⟨2, by decide⟩ : Fin (code33.extra 6))⟩), (Sum.inr ⟨6, (⟨2, by decide⟩ : Fin (code33.extra 6))⟩, Sum.inl 5)]

private def code34 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 4, 4].get, #v[2, 3, 3, 4, 5, 5, 5].get, #v[0, 0, 0, 0, 1, 1, 2].get⟩

private def adj34 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 3, 4], [1, 2, 6], [2, 7, 8], [6, 7, 9], [3, 5], [4, 5], [4, 9], [5, 8]]

private def witness34 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 2), (3, 1), (3, 1), (3, 1), (4, 1)], #v[(3, 1), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (4, 2), (4, 1), (4, 1)], #v[(1, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 2), (2, 1), (2, 1), (2, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (1, 1), (3, 2), (3, 1), (3, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 2), (1, 1), (1, 1), (2, 1)], #v[(4, 2), (3, 1), (3, 2), (2, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 2), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1)], #v[(3, 1), (4, 2), (2, 1), (3, 2), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(4, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled34 : Vector Nat 10 := #v[0, 0, 27, 23, 22, 15, 12, 5, 6, 4]

private def vertices34 : Vector code34.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code34.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code34.extra 5))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code34.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code34.extra 6))⟩]

private def edges34 : List (code34.Vertex × code34.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code34.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code34.extra 4))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code34.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code34.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code34.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code34.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code34.extra 6))⟩), (Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code34.extra 6))⟩, Sum.inl 5)]

def keys : List (List Nat) := [
  [32, 304, 560, 576, 848, 1104, 1108],
  [32, 304, 560, 576, 848, 1105, 1107],
  [32, 304, 560, 576, 848, 1106, 1106],
  [32, 304, 560, 576, 849, 1104, 1107],
  [32, 304, 560, 576, 849, 1105, 1106]
]

macro "mostafaReplayScoreK6From0030To0035" : term =>
  `(show MostafaFinal.ScoresOn 6 keys from
      MostafaFourCore.scoresOn_cons_of_compact code30 adj30 witness30 scaled30 6 vertices30 edges30 [32, 304, 560, 576, 848, 1104, 1108]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code31 adj31 witness31 scaled31 2 vertices31 edges31 [32, 304, 560, 576, 848, 1105, 1107]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code32 adj32 witness32 scaled32 6 vertices32 edges32 [32, 304, 560, 576, 848, 1106, 1106]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code33 adj33 witness33 scaled33 2 vertices33 edges33 [32, 304, 560, 576, 849, 1104, 1107]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code34 adj34 witness34 scaled34 2 vertices34 edges34 [32, 304, 560, 576, 849, 1105, 1106]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 6))

end ScoreK6From0030To0035

namespace ScoreK6From0035To0040

private def code35 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 4, 4].get, #v[2, 3, 3, 4, 5, 5, 5].get, #v[0, 0, 0, 0, 2, 0, 2].get⟩

private def adj35 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 3, 4], [1, 2, 6], [2, 5, 8], [4, 7, 9], [3, 7], [5, 6], [4, 9], [5, 8]]

private def witness35 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (4, 2), (3, 1), (4, 2)], #v[(3, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 2), (2, 1), (3, 1), (4, 1), (5, 3)], #v[(1, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (2, 1), (3, 2), (2, 1), (3, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 2), (1, 1), (2, 1), (3, 1), (4, 3)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (3, 2), (2, 1), (1, 1), (2, 2)], #v[(3, 1), (4, 2), (2, 1), (3, 2), (1, 1), (0, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 2), (2, 1), (0, 1), (1, 1), (4, 3), (3, 1)], #v[(4, 2), (3, 1), (3, 2), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 2), (4, 3), (3, 2), (0, 1), (1, 1)], #v[(4, 2), (5, 3), (3, 2), (4, 3), (2, 2), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled35 : Vector Nat 10 := #v[0, 0, 91, 71, 78, 54, 28, 29, 13, 8]

private def vertices35 : Vector code35.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code35.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code35.extra 4))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code35.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code35.extra 6))⟩]

private def edges35 : List (code35.Vertex × code35.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code35.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code35.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code35.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code35.extra 4))⟩, Sum.inl 5), (Sum.inl 4, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code35.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code35.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code35.extra 6))⟩), (Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code35.extra 6))⟩, Sum.inl 5)]

private def code36 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 4, 4].get, #v[2, 3, 3, 4, 5, 5, 5].get, #v[0, 0, 0, 0, 2, 1, 1].get⟩

private def adj36 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 3, 4], [1, 2, 6], [2, 8, 9], [7, 8, 9], [3, 7], [5, 6], [4, 5], [4, 5]]

private def witness36 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 2), (3, 1), (4, 1), (3, 1), (3, 1)], #v[(3, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(1, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 2), (2, 1), (3, 1), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 2), (3, 1), (3, 2), (1, 1), (1, 1)], #v[(4, 2), (4, 1), (3, 2), (3, 1), (2, 2), (0, 1), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (3, 2), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 2)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (3, 1), (2, 1), (2, 2), (0, 1)]]

private def scaled36 : Vector Nat 10 := #v[0, 0, 30, 26, 21, 11, 12, 10, 4, 4]

private def vertices36 : Vector code36.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code36.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code36.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code36.extra 5))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code36.extra 6))⟩]

private def edges36 : List (code36.Vertex × code36.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code36.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code36.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code36.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code36.extra 4))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code36.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code36.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code36.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code36.extra 6))⟩, Sum.inl 5)]

private def code37 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 4, 4].get, #v[2, 3, 3, 4, 5, 5, 5].get, #v[0, 0, 0, 1, 1, 0, 2].get⟩

private def adj37 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 3, 6], [1, 2, 7], [5, 6, 8], [4, 7, 9], [2, 4], [3, 5], [4, 9], [5, 8]]

private def witness37 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (2, 1), (3, 1), (4, 1), (5, 3)], #v[(3, 1), (0, 1), (2, 1), (1, 1), (4, 2), (3, 1), (3, 1), (2, 1), (5, 3), (4, 1)], #v[(1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (1, 1), (2, 1), (3, 1), (4, 3)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (2, 1), (1, 1), (4, 3), (3, 1)], #v[(3, 1), (4, 2), (2, 1), (3, 2), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 2)], #v[(4, 2), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 2), (2, 1), (3, 2)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 2), (0, 1), (3, 2), (2, 1)], #v[(4, 1), (5, 3), (3, 1), (4, 3), (1, 1), (2, 2), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(5, 3), (4, 1), (4, 3), (3, 1), (2, 2), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled37 : Vector Nat 10 := #v[0, 0, 73, 73, 61, 61, 48, 48, 10, 10]

private def vertices37 : Vector code37.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code37.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code37.extra 4))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code37.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code37.extra 6))⟩]

private def edges37 : List (code37.Vertex × code37.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code37.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code37.extra 3))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code37.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code37.extra 4))⟩, Sum.inl 5), (Sum.inl 4, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code37.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code37.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code37.extra 6))⟩), (Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code37.extra 6))⟩, Sum.inl 5)]

private def code38 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 4, 4].get, #v[2, 3, 3, 4, 5, 5, 5].get, #v[0, 0, 0, 1, 1, 1, 1].get⟩

private def adj38 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 3, 6], [1, 2, 7], [6, 8, 9], [7, 8, 9], [2, 4], [3, 5], [4, 5], [4, 5]]

private def witness38 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(3, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (3, 1), (2, 1), (4, 1), (4, 1)], #v[(1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (3, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (0, 1), (2, 2), (1, 1), (3, 2), (1, 1), (1, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (2, 2), (0, 1), (3, 2), (1, 1), (1, 1), (1, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (3, 2), (0, 1), (3, 1), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 2), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1)], #v[(4, 1), (4, 1), (3, 1), (3, 1), (1, 1), (1, 1), (2, 1), (2, 1), (0, 1), (2, 2)], #v[(4, 1), (4, 1), (3, 1), (3, 1), (1, 1), (1, 1), (2, 1), (2, 1), (2, 2), (0, 1)]]

private def scaled38 : Vector Nat 10 := #v[0, 0, 26, 26, 15, 15, 16, 16, 3, 3]

private def vertices38 : Vector code38.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code38.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code38.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code38.extra 5))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code38.extra 6))⟩]

private def edges38 : List (code38.Vertex × code38.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code38.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code38.extra 3))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code38.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code38.extra 4))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code38.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code38.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code38.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code38.extra 6))⟩, Sum.inl 5)]

private def code39 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 4, 4].get, #v[2, 3, 3, 4, 5, 5, 5].get, #v[0, 0, 1, 0, 0, 0, 3].get⟩

private def adj39 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 6], [1, 5, 6], [2, 5, 7], [3, 4, 9], [2, 3], [4, 8], [7, 9], [5, 8]]

private def witness39 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(4, 1), (0, 1), (3, 1), (1, 1), (3, 1), (2, 1), (2, 1), (4, 1), (4, 1), (3, 1)], #v[(1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (4, 1), (3, 1), (3, 1), (2, 1), (2, 1), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled39 : Vector Nat 10 := #v[0, 0, 21, 21, 25, 25, 8, 7, 2, 7]

private def vertices39 : Vector code39.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code39.extra 2))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code39.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code39.extra 6))⟩, Sum.inr ⟨6, (⟨2, by decide⟩ : Fin (code39.extra 6))⟩]

private def edges39 : List (code39.Vertex × code39.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code39.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code39.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code39.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code39.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code39.extra 6))⟩), (Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code39.extra 6))⟩, Sum.inr ⟨6, (⟨2, by decide⟩ : Fin (code39.extra 6))⟩), (Sum.inr ⟨6, (⟨2, by decide⟩ : Fin (code39.extra 6))⟩, Sum.inl 5)]

def keys : List (List Nat) := [
  [32, 304, 560, 576, 850, 1104, 1106],
  [32, 304, 560, 576, 850, 1105, 1105],
  [32, 304, 560, 577, 849, 1104, 1106],
  [32, 304, 560, 577, 849, 1105, 1105],
  [32, 304, 561, 576, 848, 1104, 1107]
]

macro "mostafaReplayScoreK6From0035To0040" : term =>
  `(show MostafaFinal.ScoresOn 6 keys from
      MostafaFourCore.scoresOn_cons_of_compact code35 adj35 witness35 scaled35 6 vertices35 edges35 [32, 304, 560, 576, 850, 1104, 1106]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code36 adj36 witness36 scaled36 2 vertices36 edges36 [32, 304, 560, 576, 850, 1105, 1105]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code37 adj37 witness37 scaled37 6 vertices37 edges37 [32, 304, 560, 577, 849, 1104, 1106]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code38 adj38 witness38 scaled38 2 vertices38 edges38 [32, 304, 560, 577, 849, 1105, 1105]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code39 adj39 witness39 scaled39 2 vertices39 edges39 [32, 304, 561, 576, 848, 1104, 1107]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 6))

end ScoreK6From0035To0040

namespace ScoreK6From0040To0045

private def code40 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 4, 4].get, #v[2, 3, 3, 4, 5, 5, 5].get, #v[0, 0, 1, 0, 0, 1, 2].get⟩

private def adj40 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 6], [1, 5, 6], [2, 7, 8], [3, 7, 9], [2, 3], [4, 5], [4, 9], [5, 8]]

private def witness40 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (4, 2), (2, 1), (3, 1), (3, 1), (4, 1)], #v[(4, 1), (0, 1), (3, 1), (1, 1), (4, 2), (2, 1), (2, 1), (3, 1), (4, 1), (3, 1)], #v[(1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (3, 2), (1, 1), (2, 1), (2, 1), (3, 1)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (3, 2), (1, 1), (1, 1), (2, 1), (3, 1), (2, 1)], #v[(2, 1), (4, 2), (1, 1), (3, 2), (0, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1)], #v[(4, 2), (2, 1), (3, 2), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 2), (3, 1), (3, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 2), (0, 1), (2, 1), (2, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled40 : Vector Nat 10 := #v[0, 0, 23, 23, 19, 19, 12, 6, 6, 6]

private def vertices40 : Vector code40.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code40.extra 2))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code40.extra 5))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code40.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code40.extra 6))⟩]

private def edges40 : List (code40.Vertex × code40.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code40.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code40.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code40.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code40.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code40.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code40.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code40.extra 6))⟩), (Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code40.extra 6))⟩, Sum.inl 5)]

private def code41 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 4, 4].get, #v[2, 3, 3, 4, 5, 5, 5].get, #v[0, 0, 1, 0, 1, 0, 2].get⟩

private def adj41 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 6], [1, 6, 7], [2, 5, 8], [4, 7, 9], [2, 3], [3, 5], [4, 9], [5, 8]]

private def witness41 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 2), (3, 1), (4, 2)], #v[(4, 1), (0, 1), (3, 1), (1, 1), (4, 2), (3, 1), (2, 1), (2, 1), (5, 3), (4, 1)], #v[(1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 2), (2, 1), (3, 2)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (3, 2), (2, 1), (1, 1), (1, 1), (4, 3), (3, 1)], #v[(2, 1), (4, 2), (1, 1), (3, 2), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 2)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 2), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (0, 1), (2, 1), (3, 1), (4, 3)], #v[(4, 2), (2, 1), (3, 2), (1, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 2), (2, 1)], #v[(3, 1), (5, 3), (2, 1), (4, 3), (1, 1), (2, 2), (3, 1), (3, 2), (0, 1), (1, 1)], #v[(4, 2), (4, 1), (3, 2), (3, 1), (2, 2), (1, 1), (4, 3), (2, 1), (1, 1), (0, 1)]]

private def scaled41 : Vector Nat 10 := #v[0, 0, 77, 65, 69, 63, 40, 43, 11, 10]

private def vertices41 : Vector code41.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code41.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code41.extra 4))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code41.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code41.extra 6))⟩]

private def edges41 : List (code41.Vertex × code41.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code41.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code41.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code41.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code41.extra 4))⟩, Sum.inl 5), (Sum.inl 4, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code41.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code41.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code41.extra 6))⟩), (Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code41.extra 6))⟩, Sum.inl 5)]

private def code42 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 4, 4].get, #v[2, 3, 3, 4, 5, 5, 5].get, #v[0, 0, 1, 0, 1, 1, 1].get⟩

private def adj42 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 6], [1, 6, 7], [2, 8, 9], [7, 8, 9], [2, 3], [3, 5], [4, 5], [4, 5]]

private def witness42 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (4, 2), (2, 1), (4, 1), (3, 1), (3, 1)], #v[(4, 1), (0, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (4, 1)], #v[(1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (3, 2), (1, 1), (3, 1), (2, 1), (2, 1)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 2), (2, 1), (3, 2), (1, 1), (1, 1)], #v[(4, 2), (3, 1), (3, 2), (2, 1), (2, 2), (0, 1), (3, 1), (1, 1), (1, 1), (1, 1)], #v[(2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (0, 1), (2, 1), (3, 1), (3, 1)], #v[(4, 1), (2, 1), (3, 1), (1, 1), (3, 2), (1, 1), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 2)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (3, 1), (2, 1), (2, 2), (0, 1)]]

private def scaled42 : Vector Nat 10 := #v[0, 0, 26, 24, 17, 15, 16, 14, 4, 4]

private def vertices42 : Vector code42.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code42.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code42.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code42.extra 5))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code42.extra 6))⟩]

private def edges42 : List (code42.Vertex × code42.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code42.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code42.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code42.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code42.extra 4))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code42.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code42.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code42.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code42.extra 6))⟩, Sum.inl 5)]

private def code43 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 4, 4].get, #v[2, 3, 3, 4, 5, 5, 5].get, #v[0, 0, 2, 0, 0, 0, 2].get⟩

private def adj43 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 6], [1, 5, 7], [2, 5, 8], [3, 4, 9], [2, 7], [3, 6], [4, 9], [5, 8]]

private def witness43 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (5, 2), (1, 1), (4, 2), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 2)], #v[(5, 2), (0, 1), (4, 2), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 2), (3, 1)], #v[(1, 1), (4, 2), (0, 1), (3, 2), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 2)], #v[(4, 2), (1, 1), (3, 2), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 2), (2, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (1, 1), (2, 2)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (2, 2), (1, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (0, 1), (1, 1), (3, 1), (4, 3)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1), (4, 3), (3, 1)], #v[(3, 1), (4, 2), (2, 1), (3, 2), (1, 1), (2, 2), (3, 1), (4, 3), (0, 1), (1, 1)], #v[(4, 2), (3, 1), (3, 2), (2, 1), (2, 2), (1, 1), (4, 3), (3, 1), (1, 1), (0, 1)]]

private def scaled43 : Vector Nat 10 := #v[0, 0, 72, 72, 74, 74, 29, 29, 11, 11]

private def vertices43 : Vector code43.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code43.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code43.extra 2))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code43.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code43.extra 6))⟩]

private def edges43 : List (code43.Vertex × code43.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code43.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code43.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code43.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code43.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code43.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code43.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code43.extra 6))⟩), (Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code43.extra 6))⟩, Sum.inl 5)]

private def code44 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 4, 4].get, #v[2, 3, 3, 4, 5, 5, 5].get, #v[0, 0, 2, 0, 0, 1, 1].get⟩

private def adj44 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 6], [1, 5, 7], [2, 8, 9], [3, 8, 9], [2, 7], [3, 6], [4, 5], [4, 5]]

private def witness44 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (5, 1), (1, 1), (4, 1), (2, 1), (4, 2), (2, 1), (3, 1), (3, 1), (3, 1)], #v[(5, 1), (0, 1), (4, 1), (1, 1), (4, 2), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1)], #v[(1, 1), (4, 1), (0, 1), (3, 1), (1, 1), (3, 2), (1, 1), (2, 1), (2, 1), (2, 1)], #v[(4, 1), (1, 1), (3, 1), (0, 1), (3, 2), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(2, 1), (4, 2), (1, 1), (3, 2), (0, 1), (2, 2), (2, 1), (3, 1), (1, 1), (1, 1)], #v[(4, 2), (2, 1), (3, 2), (1, 1), (2, 2), (0, 1), (3, 1), (2, 1), (1, 1), (1, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1), (0, 1), (2, 2)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 2), (0, 1)]]

private def scaled44 : Vector Nat 10 := #v[0, 0, 24, 24, 17, 17, 14, 14, 5, 5]

private def vertices44 : Vector code44.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code44.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code44.extra 2))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code44.extra 5))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code44.extra 6))⟩]

private def edges44 : List (code44.Vertex × code44.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code44.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code44.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code44.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code44.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code44.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code44.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code44.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code44.extra 6))⟩, Sum.inl 5)]

def keys : List (List Nat) := [
  [32, 304, 561, 576, 848, 1105, 1106],
  [32, 304, 561, 576, 849, 1104, 1106],
  [32, 304, 561, 576, 849, 1105, 1105],
  [32, 304, 562, 576, 848, 1104, 1106],
  [32, 304, 562, 576, 848, 1105, 1105]
]

macro "mostafaReplayScoreK6From0040To0045" : term =>
  `(show MostafaFinal.ScoresOn 6 keys from
      MostafaFourCore.scoresOn_cons_of_compact code40 adj40 witness40 scaled40 2 vertices40 edges40 [32, 304, 561, 576, 848, 1105, 1106]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code41 adj41 witness41 scaled41 6 vertices41 edges41 [32, 304, 561, 576, 849, 1104, 1106]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code42 adj42 witness42 scaled42 2 vertices42 edges42 [32, 304, 561, 576, 849, 1105, 1105]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code43 adj43 witness43 scaled43 6 vertices43 edges43 [32, 304, 562, 576, 848, 1104, 1106]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code44 adj44 witness44 scaled44 2 vertices44 edges44 [32, 304, 562, 576, 848, 1105, 1105]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 6))

end ScoreK6From0040To0045

namespace ScoreK6From0045To0050

private def code45 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 4, 4].get, #v[2, 3, 3, 4, 5, 5, 5].get, #v[0, 1, 0, 0, 0, 0, 3].get⟩

private def adj45 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 5], [1, 4], [2, 3, 6], [2, 6, 7], [4, 5, 9], [5, 8], [7, 9], [6, 8]]

private def witness45 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 2), (3, 1), (4, 1), (4, 2)], #v[(4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (4, 2), (3, 1), (5, 2), (5, 1), (4, 1)], #v[(1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 2), (2, 1), (3, 1), (3, 2)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (3, 2), (2, 1), (4, 2), (4, 1), (3, 1)], #v[(2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 2), (1, 1), (3, 2), (3, 1), (2, 1)], #v[(2, 1), (4, 2), (1, 1), (3, 2), (2, 2), (0, 1), (1, 1), (1, 1), (2, 1), (2, 1)], #v[(3, 2), (3, 1), (2, 2), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (5, 2), (2, 1), (4, 2), (3, 2), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (5, 1), (3, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 2), (4, 1), (3, 2), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled45 : Vector Nat 10 := #v[0, 0, 22, 16, 32, 20, 24, 6, 2, 8]

private def vertices45 : Vector code45.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code45.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code45.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code45.extra 6))⟩, Sum.inr ⟨6, (⟨2, by decide⟩ : Fin (code45.extra 6))⟩]

private def edges45 : List (code45.Vertex × code45.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code45.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code45.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code45.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code45.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code45.extra 6))⟩), (Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code45.extra 6))⟩, Sum.inr ⟨6, (⟨2, by decide⟩ : Fin (code45.extra 6))⟩), (Sum.inr ⟨6, (⟨2, by decide⟩ : Fin (code45.extra 6))⟩, Sum.inl 5)]

private def code46 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 4, 4].get, #v[2, 3, 3, 4, 5, 5, 5].get, #v[0, 1, 0, 0, 0, 1, 2].get⟩

private def adj46 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 5], [1, 4], [2, 3, 6], [2, 7, 8], [4, 7, 9], [5, 6], [5, 9], [6, 8]]

private def witness46 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 2)], #v[(4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 2)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(3, 1), (5, 2), (2, 1), (4, 2), (3, 2), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1)], #v[(4, 2), (4, 1), (3, 2), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled46 : Vector Nat 10 := #v[0, 0, 25, 16, 34, 15, 19, 2, 4, 5]

private def vertices46 : Vector code46.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code46.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code46.extra 5))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code46.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code46.extra 6))⟩]

private def edges46 : List (code46.Vertex × code46.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code46.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code46.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code46.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code46.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code46.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code46.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code46.extra 6))⟩), (Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code46.extra 6))⟩, Sum.inl 5)]

private def code47 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 4, 4].get, #v[2, 3, 3, 4, 5, 5, 5].get, #v[0, 1, 0, 0, 1, 0, 2].get⟩

private def adj47 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 5], [1, 4], [2, 3, 7], [2, 6, 8], [5, 7, 9], [4, 6], [5, 9], [6, 8]]

private def witness47 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 2)], #v[(4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (4, 1), (4, 1), (3, 1), (5, 1), (5, 1)], #v[(1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 2)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1), (2, 1), (4, 1), (4, 1)], #v[(2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (1, 1), (3, 1), (3, 1)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 2)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(3, 1), (5, 1), (2, 1), (4, 1), (3, 1), (1, 1), (2, 2), (3, 2), (0, 1), (1, 1)], #v[(4, 2), (5, 1), (3, 2), (4, 1), (3, 1), (2, 2), (1, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled47 : Vector Nat 10 := #v[0, 0, 28, 16, 32, 20, 15, 12, 3, 2]

private def vertices47 : Vector code47.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code47.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code47.extra 4))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code47.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code47.extra 6))⟩]

private def edges47 : List (code47.Vertex × code47.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code47.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code47.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code47.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code47.extra 4))⟩, Sum.inl 5), (Sum.inl 4, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code47.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code47.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code47.extra 6))⟩), (Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code47.extra 6))⟩, Sum.inl 5)]

private def code48 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 4, 4].get, #v[2, 3, 3, 4, 5, 5, 5].get, #v[0, 1, 0, 0, 1, 1, 1].get⟩

private def adj48 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 5], [1, 4], [2, 3, 7], [2, 8, 9], [7, 8, 9], [4, 6], [5, 6], [5, 6]]

private def witness48 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (4, 3), (3, 1), (3, 1), (3, 1)], #v[(4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (4, 1), (4, 1), (3, 1), (5, 2), (5, 2)], #v[(1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 3), (2, 1), (2, 1), (2, 1)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1), (2, 1), (4, 2), (4, 2)], #v[(2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (1, 1), (3, 2), (3, 2)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 2), (3, 3), (1, 1), (1, 1)], #v[(4, 3), (4, 1), (3, 3), (3, 1), (2, 1), (2, 2), (0, 1), (1, 1), (1, 1), (1, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 3), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(3, 1), (5, 2), (2, 1), (4, 2), (3, 2), (1, 1), (1, 1), (2, 1), (0, 1), (2, 2)], #v[(3, 1), (5, 2), (2, 1), (4, 2), (3, 2), (1, 1), (1, 1), (2, 1), (2, 2), (0, 1)]]

private def scaled48 : Vector Nat 10 := #v[0, 0, 86, 48, 102, 53, 37, 40, 9, 9]

private def vertices48 : Vector code48.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code48.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code48.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code48.extra 5))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code48.extra 6))⟩]

private def edges48 : List (code48.Vertex × code48.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code48.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code48.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code48.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code48.extra 4))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code48.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code48.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code48.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code48.extra 6))⟩, Sum.inl 5)]

private def code49 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 4, 4].get, #v[2, 3, 3, 4, 5, 5, 5].get, #v[0, 1, 0, 1, 0, 0, 2].get⟩

private def adj49 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 7], [1, 4], [2, 3, 6], [6, 7, 8], [4, 5, 9], [2, 5], [5, 9], [6, 8]]

private def witness49 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (4, 1), (4, 1)], #v[(4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (3, 1), (3, 1)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 2)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 2), (1, 1)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 2)], #v[(4, 1), (5, 2), (3, 1), (4, 2), (3, 2), (1, 1), (2, 2), (2, 1), (0, 1), (1, 1)], #v[(4, 1), (4, 1), (3, 1), (3, 1), (2, 1), (2, 2), (1, 1), (3, 2), (1, 1), (0, 1)]]

private def scaled49 : Vector Nat 10 := #v[0, 0, 22, 16, 36, 14, 24, 8, 2, 4]

private def vertices49 : Vector code49.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code49.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code49.extra 3))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code49.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code49.extra 6))⟩]

private def edges49 : List (code49.Vertex × code49.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code49.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code49.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code49.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code49.extra 3))⟩, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code49.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code49.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code49.extra 6))⟩), (Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code49.extra 6))⟩, Sum.inl 5)]

def keys : List (List Nat) := [
  [32, 305, 560, 576, 848, 1104, 1107],
  [32, 305, 560, 576, 848, 1105, 1106],
  [32, 305, 560, 576, 849, 1104, 1106],
  [32, 305, 560, 576, 849, 1105, 1105],
  [32, 305, 560, 577, 848, 1104, 1106]
]

macro "mostafaReplayScoreK6From0045To0050" : term =>
  `(show MostafaFinal.ScoresOn 6 keys from
      MostafaFourCore.scoresOn_cons_of_compact code45 adj45 witness45 scaled45 2 vertices45 edges45 [32, 305, 560, 576, 848, 1104, 1107]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code46 adj46 witness46 scaled46 2 vertices46 edges46 [32, 305, 560, 576, 848, 1105, 1106]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code47 adj47 witness47 scaled47 2 vertices47 edges47 [32, 305, 560, 576, 849, 1104, 1106]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code48 adj48 witness48 scaled48 6 vertices48 edges48 [32, 305, 560, 576, 849, 1105, 1105]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code49 adj49 witness49 scaled49 2 vertices49 edges49 [32, 305, 560, 577, 848, 1104, 1106]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 6))

end ScoreK6From0045To0050

namespace ScoreK6From0050To0055

private def code50 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 4, 4].get, #v[2, 3, 3, 4, 5, 5, 5].get, #v[0, 1, 0, 1, 0, 1, 1].get⟩

private def adj50 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 7], [1, 4], [2, 3, 6], [7, 8, 9], [4, 8, 9], [2, 5], [5, 6], [5, 6]]

private def witness50 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (4, 2), (4, 2)], #v[(4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (5, 3), (3, 1), (4, 1), (4, 1), (4, 1)], #v[(1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (3, 2), (3, 2)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (4, 3), (2, 1), (3, 1), (3, 1), (3, 1)], #v[(2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 3), (1, 1), (2, 1), (2, 1), (2, 1)], #v[(3, 1), (5, 3), (2, 1), (4, 3), (3, 3), (0, 1), (2, 2), (1, 1), (1, 1), (1, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 2), (0, 1), (3, 3), (1, 1), (1, 1)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (2, 1), (1, 1), (3, 3), (0, 1), (2, 1), (2, 1)], #v[(4, 2), (4, 1), (3, 2), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 2)], #v[(4, 2), (4, 1), (3, 2), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 2), (0, 1)]]

private def scaled50 : Vector Nat 10 := #v[0, 0, 74, 48, 110, 31, 63, 30, 11, 11]

private def vertices50 : Vector code50.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code50.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code50.extra 3))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code50.extra 5))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code50.extra 6))⟩]

private def edges50 : List (code50.Vertex × code50.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code50.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code50.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code50.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code50.extra 3))⟩, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code50.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code50.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code50.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code50.extra 6))⟩, Sum.inl 5)]

private def code51 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 4, 4].get, #v[2, 3, 3, 4, 5, 5, 5].get, #v[0, 1, 1, 0, 0, 0, 2].get⟩

private def adj51 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 5, 7], [1, 4], [3, 6, 7], [2, 6, 8], [4, 5, 9], [2, 4], [5, 9], [6, 8]]

private def witness51 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (5, 1), (1, 1), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2)], #v[(5, 1), (0, 1), (4, 1), (1, 1), (2, 1), (4, 1), (3, 1), (3, 1), (5, 2), (4, 1)], #v[(1, 1), (4, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2)], #v[(4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (3, 1), (2, 1), (2, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 2)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 2), (1, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 1), (3, 1)], #v[(3, 1), (5, 2), (2, 1), (4, 2), (3, 2), (1, 1), (2, 2), (3, 1), (0, 1), (1, 1)], #v[(4, 2), (4, 1), (3, 2), (3, 1), (2, 1), (2, 2), (1, 1), (3, 1), (1, 1), (0, 1)]]

private def scaled51 : Vector Nat 10 := #v[0, 0, 20, 16, 32, 18, 23, 12, 3, 4]

private def vertices51 : Vector code51.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code51.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code51.extra 2))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code51.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code51.extra 6))⟩]

private def edges51 : List (code51.Vertex × code51.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code51.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code51.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code51.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code51.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code51.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code51.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code51.extra 6))⟩), (Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code51.extra 6))⟩, Sum.inl 5)]

private def code52 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 4, 4].get, #v[2, 3, 3, 4, 5, 5, 5].get, #v[0, 1, 1, 0, 0, 1, 1].get⟩

private def adj52 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 5, 7], [1, 4], [3, 6, 7], [2, 8, 9], [4, 8, 9], [2, 4], [5, 6], [5, 6]]

private def witness52 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (5, 1), (1, 1), (4, 1), (3, 1), (2, 1), (4, 3), (2, 1), (3, 1), (3, 1)], #v[(5, 1), (0, 1), (4, 1), (1, 1), (2, 1), (5, 3), (3, 1), (3, 1), (4, 1), (4, 1)], #v[(1, 1), (4, 1), (0, 1), (3, 1), (2, 1), (1, 1), (3, 3), (1, 1), (2, 1), (2, 1)], #v[(4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (4, 3), (2, 1), (2, 1), (3, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 3), (1, 1), (1, 1), (2, 1), (2, 1)], #v[(2, 1), (5, 3), (1, 1), (4, 3), (3, 3), (0, 1), (2, 2), (2, 1), (1, 1), (1, 1)], #v[(4, 3), (3, 1), (3, 3), (2, 1), (1, 1), (2, 2), (0, 1), (2, 1), (1, 1), (1, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 2), (3, 2)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (0, 1), (2, 2)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 2), (0, 1)]]

private def scaled52 : Vector Nat 10 := #v[0, 0, 66, 48, 100, 41, 57, 46, 13, 13]

private def vertices52 : Vector code52.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code52.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code52.extra 2))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code52.extra 5))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code52.extra 6))⟩]

private def edges52 : List (code52.Vertex × code52.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code52.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code52.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code52.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code52.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code52.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code52.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code52.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code52.extra 6))⟩, Sum.inl 5)]

private def code53 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 4, 4].get, #v[2, 3, 3, 4, 5, 5, 5].get, #v[0, 2, 0, 0, 0, 0, 2].get⟩

private def adj53 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 6], [1, 5], [2, 5, 7], [3, 4], [2, 7, 8], [4, 6, 9], [6, 9], [7, 8]]

private def witness53 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 2), (3, 1), (4, 3)], #v[(5, 1), (0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (5, 2), (4, 1), (6, 3), (5, 1)], #v[(1, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 2), (2, 1), (3, 3)], #v[(4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (4, 2), (3, 1), (5, 3), (4, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 2), (1, 1), (3, 3), (2, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (4, 3), (3, 1)], #v[(2, 1), (5, 2), (1, 1), (4, 2), (2, 2), (3, 2), (0, 1), (1, 1), (1, 1), (2, 2)], #v[(3, 2), (4, 1), (2, 2), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 2), (1, 1)], #v[(3, 1), (6, 3), (2, 1), (5, 3), (3, 3), (4, 3), (1, 1), (2, 2), (0, 1), (1, 1)], #v[(4, 3), (5, 1), (3, 3), (4, 1), (2, 1), (3, 1), (2, 2), (1, 1), (1, 1), (0, 1)]]

private def scaled53 : Vector Nat 10 := #v[0, 0, 68, 48, 118, 84, 45, 63, 7, 11]

private def vertices53 : Vector code53.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code53.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code53.extra 1))⟩, Sum.inl 4, Sum.inl 5, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code53.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code53.extra 6))⟩]

private def edges53 : List (code53.Vertex × code53.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code53.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code53.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code53.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code53.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code53.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code53.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code53.extra 6))⟩), (Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code53.extra 6))⟩, Sum.inl 5)]

private def code54 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 4, 4].get, #v[2, 3, 3, 4, 5, 5, 5].get, #v[0, 2, 0, 0, 0, 1, 1].get⟩

private def adj54 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 6], [1, 5], [2, 5, 7], [3, 4], [2, 8, 9], [4, 8, 9], [6, 7], [6, 7]]

private def witness54 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (3, 1)], #v[(5, 1), (0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (5, 1), (5, 1)], #v[(1, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (2, 1)], #v[(4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (4, 1), (4, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (0, 1), (2, 2), (1, 1), (1, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 2), (0, 1), (1, 1), (1, 1)], #v[(3, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (0, 1), (2, 2)], #v[(3, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (2, 2), (0, 1)]]

private def scaled54 : Vector Nat 10 := #v[0, 0, 24, 16, 40, 28, 9, 17, 1, 1]

private def vertices54 : Vector code54.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code54.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code54.extra 1))⟩, Sum.inl 4, Sum.inl 5, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code54.extra 5))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code54.extra 6))⟩]

private def edges54 : List (code54.Vertex × code54.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code54.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code54.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code54.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code54.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code54.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code54.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code54.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code54.extra 6))⟩, Sum.inl 5)]

def keys : List (List Nat) := [
  [32, 305, 560, 577, 848, 1105, 1105],
  [32, 305, 561, 576, 848, 1104, 1106],
  [32, 305, 561, 576, 848, 1105, 1105],
  [32, 306, 560, 576, 848, 1104, 1106],
  [32, 306, 560, 576, 848, 1105, 1105]
]

macro "mostafaReplayScoreK6From0050To0055" : term =>
  `(show MostafaFinal.ScoresOn 6 keys from
      MostafaFourCore.scoresOn_cons_of_compact code50 adj50 witness50 scaled50 6 vertices50 edges50 [32, 305, 560, 577, 848, 1105, 1105]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code51 adj51 witness51 scaled51 2 vertices51 edges51 [32, 305, 561, 576, 848, 1104, 1106]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code52 adj52 witness52 scaled52 6 vertices52 edges52 [32, 305, 561, 576, 848, 1105, 1105]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code53 adj53 witness53 scaled53 6 vertices53 edges53 [32, 306, 560, 576, 848, 1104, 1106]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code54 adj54 witness54 scaled54 2 vertices54 edges54 [32, 306, 560, 576, 848, 1105, 1105]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 6))

end ScoreK6From0050To0055
