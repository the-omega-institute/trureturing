/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightOrder3
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightOrder3
   mirror-E: none(waiver:deficit-eight-mathematical-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.paper_deficit_eight; instance=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightOrder3.steps
   digest: Checked edge insertion and relabeling cover the next class representatives at the indicated order. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.FastWitness

namespace AndresRezan.ConnectedCensus.EightOrder3

def levels : ℕ → List (Labels 3)
  | 0 => [[]]
  | 1 => [[(1, 2)]]
  | 2 => [[(0, 2), (1, 2)]]
  | 3 => [[(0, 1), (0, 2), (1, 2)]]
  | _ => []

private def rows0 : Array (Array (ℕ × PermTable 3)) := #[
  #[(0, (#[1, 2, 0], #[2, 0, 1])), (0, (#[1, 0, 2], #[1, 0, 2])), (0, (#[0, 1, 2], #[0, 1, 2]))]
]

private theorem step0 : LevelCovers (levels 0) (levels 1) := by
  exact checkLevel_sound (rows := rows0) (by decide +kernel)

private def rows1 : Array (Array (ℕ × PermTable 3)) := #[
  #[(0, (#[0, 2, 1], #[0, 2, 1])), (0, (#[0, 1, 2], #[0, 1, 2])), (0, (#[], #[]))]
]

private theorem step1 : LevelCovers (levels 1) (levels 2) := by
  exact checkLevel_sound (rows := rows1) (by decide +kernel)

private def rows2 : Array (Array (ℕ × PermTable 3)) := #[
  #[(0, (#[0, 1, 2], #[0, 1, 2])), (0, (#[], #[])), (0, (#[], #[]))]
]

private theorem step2 : LevelCovers (levels 2) (levels 3) := by
  exact checkLevel_sound (rows := rows2) (by decide +kernel)

theorem steps (j : ℕ) (hj : j < 3) : LevelCovers (levels j) (levels (j+1)) := by
  interval_cases j <;> first | exact step0 | exact step1 | exact step2

def selected2 : List (Labels 3) := [[(0, 2), (1, 2)]]
theorem selected2_eq : (levels 2).filter (usableFast 8) = selected2 := by
  decide +kernel

def selected3 : List (Labels 3) := [[(0, 1), (0, 2), (1, 2)]]
theorem selected3_eq : (levels 3).filter (usableFast 8) = selected3 := by
  decide +kernel

end AndresRezan.ConnectedCensus.EightOrder3
