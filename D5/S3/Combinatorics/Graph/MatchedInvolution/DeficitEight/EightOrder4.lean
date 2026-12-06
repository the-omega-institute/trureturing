/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightOrder4
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightOrder4
   mirror-E: none(waiver:deficit-eight-mathematical-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.paper_deficit_eight; instance=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightOrder4.steps
   digest: Checked edge insertion and relabeling cover the next class representatives at the indicated order. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.FastWitness

namespace AndresRezan.ConnectedCensus.EightOrder4

def levels : ℕ → List (Labels 4)
  | 0 => [[]]
  | 1 => [[(2, 3)]]
  | 2 => [[(0, 3), (1, 2)], [(1, 3), (2, 3)]]
  | 3 => [[(0, 3), (1, 2), (2, 3)], [(0, 3), (1, 3), (2, 3)], [(1, 2), (1, 3), (2, 3)]]
  | 4 => [[(0, 2), (0, 3), (1, 2), (1, 3)], [(0, 3), (1, 2), (1, 3), (2, 3)]]
  | 5 => [[(0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]]
  | 6 => [[(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]]
  | _ => []

private def rows0 : Array (Array (ℕ × PermTable 4)) := #[
  #[(0, (#[2, 3, 0, 1], #[2, 3, 0, 1])), (0, (#[2, 0, 3, 1], #[1, 3, 0, 2])), (0, (#[2, 0, 1, 3], #[1, 2, 0, 3])), (0, (#[0, 2, 3, 1], #[0, 3, 1, 2])), (0, (#[0, 2, 1, 3], #[0, 2, 1, 3])), (0, (#[0, 1, 2, 3], #[0, 1, 2, 3]))]
]

private theorem step0 : LevelCovers (levels 0) (levels 1) := by
  exact checkLevel_sound (rows := rows0) (by decide +kernel)

private def rows1 : Array (Array (ℕ × PermTable 4)) := #[
  #[(0, (#[0, 3, 1, 2], #[0, 2, 3, 1])), (1, (#[1, 0, 3, 2], #[1, 0, 3, 2])), (1, (#[1, 0, 2, 3], #[1, 0, 2, 3])), (1, (#[0, 1, 3, 2], #[0, 1, 3, 2])), (1, (#[0, 1, 2, 3], #[0, 1, 2, 3])), (0, (#[], #[]))]
]

private theorem step1 : LevelCovers (levels 1) (levels 2) := by
  exact checkLevel_sound (rows := rows1) (by decide +kernel)

private def rows2 : Array (Array (ℕ × PermTable 4)) := #[
  #[(0, (#[2, 3, 0, 1], #[2, 3, 0, 1])), (0, (#[2, 0, 3, 1], #[1, 3, 0, 2])), (0, (#[], #[])), (0, (#[], #[])), (0, (#[0, 2, 1, 3], #[0, 2, 1, 3])), (0, (#[0, 1, 2, 3], #[0, 1, 2, 3]))],
  #[(0, (#[0, 3, 1, 2], #[0, 2, 3, 1])), (0, (#[0, 1, 3, 2], #[0, 1, 3, 2])), (1, (#[0, 1, 2, 3], #[0, 1, 2, 3])), (2, (#[0, 1, 2, 3], #[0, 1, 2, 3])), (0, (#[], #[])), (0, (#[], #[]))]
]

private theorem step2 : LevelCovers (levels 2) (levels 3) := by
  exact checkLevel_sound (rows := rows2) (by decide +kernel)

private def rows3 : Array (Array (ℕ × PermTable 4)) := #[
  #[(0, (#[0, 2, 1, 3], #[0, 2, 1, 3])), (1, (#[1, 0, 3, 2], #[1, 0, 3, 2])), (0, (#[], #[])), (0, (#[], #[])), (1, (#[0, 1, 2, 3], #[0, 1, 2, 3])), (0, (#[], #[]))],
  #[(1, (#[1, 2, 0, 3], #[2, 0, 1, 3])), (1, (#[1, 0, 2, 3], #[1, 0, 2, 3])), (0, (#[], #[])), (1, (#[0, 1, 2, 3], #[0, 1, 2, 3])), (0, (#[], #[])), (0, (#[], #[]))],
  #[(1, (#[0, 3, 1, 2], #[0, 2, 3, 1])), (1, (#[0, 1, 3, 2], #[0, 1, 3, 2])), (1, (#[0, 1, 2, 3], #[0, 1, 2, 3])), (0, (#[], #[])), (0, (#[], #[])), (0, (#[], #[]))]
]

private theorem step3 : LevelCovers (levels 3) (levels 4) := by
  exact checkLevel_sound (rows := rows3) (by decide +kernel)

private def rows4 : Array (Array (ℕ × PermTable 4)) := #[
  #[(0, (#[2, 3, 0, 1], #[2, 3, 0, 1])), (0, (#[], #[])), (0, (#[], #[])), (0, (#[], #[])), (0, (#[], #[])), (0, (#[0, 1, 2, 3], #[0, 1, 2, 3]))],
  #[(0, (#[0, 2, 1, 3], #[0, 2, 1, 3])), (0, (#[0, 1, 2, 3], #[0, 1, 2, 3])), (0, (#[], #[])), (0, (#[], #[])), (0, (#[], #[])), (0, (#[], #[]))]
]

private theorem step4 : LevelCovers (levels 4) (levels 5) := by
  exact checkLevel_sound (rows := rows4) (by decide +kernel)

private def rows5 : Array (Array (ℕ × PermTable 4)) := #[
  #[(0, (#[0, 1, 2, 3], #[0, 1, 2, 3])), (0, (#[], #[])), (0, (#[], #[])), (0, (#[], #[])), (0, (#[], #[])), (0, (#[], #[]))]
]

private theorem step5 : LevelCovers (levels 5) (levels 6) := by
  exact checkLevel_sound (rows := rows5) (by decide +kernel)

theorem steps (j : ℕ) (hj : j < 6) : LevelCovers (levels j) (levels (j+1)) := by
  interval_cases j <;> first | exact step0 | exact step1 | exact step2 | exact step3 | exact step4 | exact step5

def selected3 : List (Labels 4) := [[(0, 3), (1, 2), (2, 3)], [(0, 3), (1, 3), (2, 3)]]
theorem selected3_eq : (levels 3).filter (usableFast 8) = selected3 := by
  decide +kernel

def selected4 : List (Labels 4) := [[(0, 2), (0, 3), (1, 2), (1, 3)], [(0, 3), (1, 2), (1, 3), (2, 3)]]
theorem selected4_eq : (levels 4).filter (usableFast 8) = selected4 := by
  decide +kernel

def selected6 : List (Labels 4) := []
theorem selected6_eq : (levels 6).filter (usableFast 8) = selected6 := by
  decide +kernel

end AndresRezan.ConnectedCensus.EightOrder4
