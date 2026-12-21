/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/OrbitScoreAssembly
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/FinalCore
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Concatenate disjoint consecutive key intervals and transfer their checks. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.OrbitScoreBridge

open MostafaLeaf

namespace MostafaCompletion

theorem keyRange_append {k : Nat} {keys : List (List Nat)} {start a b : Nat}
    (ha : keyRange k keys start a) (hb : keyRange k keys (start + a) b) :
    keyRange k keys start (a + b) := by
  unfold keyRange at *
  simp only [List.take_add, List.all_append, List.drop_drop, ha, hb, Bool.and_self]

theorem all_of_keyRange {k n : Nat} {keys : List (List Nat)}
    (hlen : keys.length = n) (h : keyRange k keys 0 n) :
    keys.all (keyCheck k) = true := by
  simpa only [keyRange, List.drop_zero, List.take_of_length_le hlen.le] using h


end MostafaCompletion
