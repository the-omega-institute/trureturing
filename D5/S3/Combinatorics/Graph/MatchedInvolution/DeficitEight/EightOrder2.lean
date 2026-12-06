/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightOrder2
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightOrder2
   mirror-E: none(waiver:deficit-eight-mathematical-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.paper_deficit_eight; instance=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightOrder2.steps
   digest: Checked edge insertion and relabeling cover the next class representatives at the indicated order. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.FastWitness

namespace AndresRezan.ConnectedCensus.EightOrder2

def levels : ℕ → List (Labels 2)
  | 0 => [[]]
  | 1 => [[(0, 1)]]
  | _ => []

private def rows0 : Array (Array (ℕ × PermTable 2)) := #[
  #[(0, (#[0, 1], #[0, 1]))]
]

private theorem step0 : LevelCovers (levels 0) (levels 1) := by
  exact checkLevel_sound (rows := rows0) (by decide +kernel)

theorem steps (j : ℕ) (hj : j < 1) : LevelCovers (levels j) (levels (j+1)) := by
  interval_cases j <;> first | exact step0

def selected1 : List (Labels 2) := [[(0, 1)]]
theorem selected1_eq : (levels 1).filter (usableFast 8) = selected1 := by
  decide +kernel

end AndresRezan.ConnectedCensus.EightOrder2
