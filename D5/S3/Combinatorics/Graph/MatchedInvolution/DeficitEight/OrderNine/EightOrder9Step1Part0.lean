/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderNine/EightOrder9Step1Part0
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderNine/EightOrder9Step1Part0
   mirror-E: none(waiver:deficit-eight-mathematical-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.paper_deficit_eight; instance=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderNine/EightOrder9Step1Part0.part1_0
   digest: Checked edge insertion and relabeling cover the next class representatives at the indicated order. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderNine.EightOrder9Step0Part0

namespace AndresRezan.ConnectedCensus.EightOrder9

private def part1_0prev : List (Labels 9) := [[(7, 8)]]
private def part1_0next : List (Labels 9) := [[(5, 8), (6, 7)], [(6, 8), (7, 8)]]
private def part1_0rows : Array (Array (ℕ × PermTable 9)) := #[
  #[(0, (#[5, 8, 0, 1, 2, 3, 4, 6, 7], #[2, 3, 4, 5, 6, 0, 7, 8, 1])), (0, (#[5, 0, 8, 1, 2, 3, 4, 6, 7], #[1, 3, 4, 5, 6, 0, 7, 8, 2])), (0, (#[5, 0, 1, 8, 2, 3, 4, 6, 7], #[1, 2, 4, 5, 6, 0, 7, 8, 3])), (0, (#[5, 0, 1, 2, 8, 3, 4, 6, 7], #[1, 2, 3, 5, 6, 0, 7, 8, 4])), (0, (#[5, 0, 1, 2, 3, 8, 4, 6, 7], #[1, 2, 3, 4, 6, 0, 7, 8, 5])), (0, (#[5, 0, 1, 2, 3, 4, 8, 6, 7], #[1, 2, 3, 4, 5, 0, 7, 8, 6])), (1, (#[6, 0, 1, 2, 3, 4, 5, 8, 7], #[1, 2, 3, 4, 5, 6, 0, 8, 7])), (1, (#[6, 0, 1, 2, 3, 4, 5, 7, 8], #[1, 2, 3, 4, 5, 6, 0, 7, 8])), (0, (#[0, 5, 8, 1, 2, 3, 4, 6, 7], #[0, 3, 4, 5, 6, 1, 7, 8, 2])), (0, (#[0, 5, 1, 8, 2, 3, 4, 6, 7], #[0, 2, 4, 5, 6, 1, 7, 8, 3])), (0, (#[0, 5, 1, 2, 8, 3, 4, 6, 7], #[0, 2, 3, 5, 6, 1, 7, 8, 4])), (0, (#[0, 5, 1, 2, 3, 8, 4, 6, 7], #[0, 2, 3, 4, 6, 1, 7, 8, 5])), (0, (#[0, 5, 1, 2, 3, 4, 8, 6, 7], #[0, 2, 3, 4, 5, 1, 7, 8, 6])), (1, (#[0, 6, 1, 2, 3, 4, 5, 8, 7], #[0, 2, 3, 4, 5, 6, 1, 8, 7])), (1, (#[0, 6, 1, 2, 3, 4, 5, 7, 8], #[0, 2, 3, 4, 5, 6, 1, 7, 8])), (0, (#[0, 1, 5, 8, 2, 3, 4, 6, 7], #[0, 1, 4, 5, 6, 2, 7, 8, 3])), (0, (#[0, 1, 5, 2, 8, 3, 4, 6, 7], #[0, 1, 3, 5, 6, 2, 7, 8, 4])), (0, (#[0, 1, 5, 2, 3, 8, 4, 6, 7], #[0, 1, 3, 4, 6, 2, 7, 8, 5])), (0, (#[0, 1, 5, 2, 3, 4, 8, 6, 7], #[0, 1, 3, 4, 5, 2, 7, 8, 6])), (1, (#[0, 1, 6, 2, 3, 4, 5, 8, 7], #[0, 1, 3, 4, 5, 6, 2, 8, 7])), (1, (#[0, 1, 6, 2, 3, 4, 5, 7, 8], #[0, 1, 3, 4, 5, 6, 2, 7, 8])), (0, (#[0, 1, 2, 5, 8, 3, 4, 6, 7], #[0, 1, 2, 5, 6, 3, 7, 8, 4])), (0, (#[0, 1, 2, 5, 3, 8, 4, 6, 7], #[0, 1, 2, 4, 6, 3, 7, 8, 5])), (0, (#[0, 1, 2, 5, 3, 4, 8, 6, 7], #[0, 1, 2, 4, 5, 3, 7, 8, 6])), (1, (#[0, 1, 2, 6, 3, 4, 5, 8, 7], #[0, 1, 2, 4, 5, 6, 3, 8, 7])), (1, (#[0, 1, 2, 6, 3, 4, 5, 7, 8], #[0, 1, 2, 4, 5, 6, 3, 7, 8])), (0, (#[0, 1, 2, 3, 5, 8, 4, 6, 7], #[0, 1, 2, 3, 6, 4, 7, 8, 5])), (0, (#[0, 1, 2, 3, 5, 4, 8, 6, 7], #[0, 1, 2, 3, 5, 4, 7, 8, 6])), (1, (#[0, 1, 2, 3, 6, 4, 5, 8, 7], #[0, 1, 2, 3, 5, 6, 4, 8, 7])), (1, (#[0, 1, 2, 3, 6, 4, 5, 7, 8], #[0, 1, 2, 3, 5, 6, 4, 7, 8])), (0, (#[0, 1, 2, 3, 4, 5, 8, 6, 7], #[0, 1, 2, 3, 4, 5, 7, 8, 6])), (1, (#[0, 1, 2, 3, 4, 6, 5, 8, 7], #[0, 1, 2, 3, 4, 6, 5, 8, 7])), (1, (#[0, 1, 2, 3, 4, 6, 5, 7, 8], #[0, 1, 2, 3, 4, 6, 5, 7, 8])), (1, (#[0, 1, 2, 3, 4, 5, 6, 8, 7], #[0, 1, 2, 3, 4, 5, 6, 8, 7])), (1, (#[0, 1, 2, 3, 4, 5, 6, 7, 8], #[0, 1, 2, 3, 4, 5, 6, 7, 8])), (0, (#[], #[]))]
]

theorem part1_0 : LevelCovers part1_0prev (levels 2) := by
  apply covers_selectNext (indices := [0, 1]) (localNext := part1_0next)
  · exact checkLevel_sound (rows := part1_0rows) (by decide +kernel)
  · decide +kernel

end AndresRezan.ConnectedCensus.EightOrder9
