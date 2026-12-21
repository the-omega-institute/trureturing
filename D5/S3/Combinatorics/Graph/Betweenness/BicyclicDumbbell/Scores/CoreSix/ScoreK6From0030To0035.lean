/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreSix/ScoreK6From0030To0035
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
