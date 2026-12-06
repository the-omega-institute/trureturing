/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderEight/EightOrder8Step1Part0
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderEight/EightOrder8Step1Part0
   mirror-E: none(waiver:deficit-eight-mathematical-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.paper_deficit_eight; instance=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderEight/EightOrder8Step1Part0.part1_0
   digest: Checked edge insertion and relabeling cover the next class representatives at the indicated order. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderEight.EightOrder8Step0Part0

namespace AndresRezan.ConnectedCensus.EightOrder8

private def part1_0prev : List (Labels 8) := [[(6, 7)]]
private def part1_0next : List (Labels 8) := [[(4, 7), (5, 6)], [(5, 7), (6, 7)]]
private def part1_0rows : Array (Array (ℕ × PermTable 8)) := #[
  #[(0, (#[4, 7, 0, 1, 2, 3, 5, 6], #[2, 3, 4, 5, 0, 6, 7, 1])), (0, (#[4, 0, 7, 1, 2, 3, 5, 6], #[1, 3, 4, 5, 0, 6, 7, 2])), (0, (#[4, 0, 1, 7, 2, 3, 5, 6], #[1, 2, 4, 5, 0, 6, 7, 3])), (0, (#[4, 0, 1, 2, 7, 3, 5, 6], #[1, 2, 3, 5, 0, 6, 7, 4])), (0, (#[4, 0, 1, 2, 3, 7, 5, 6], #[1, 2, 3, 4, 0, 6, 7, 5])), (1, (#[5, 0, 1, 2, 3, 4, 7, 6], #[1, 2, 3, 4, 5, 0, 7, 6])), (1, (#[5, 0, 1, 2, 3, 4, 6, 7], #[1, 2, 3, 4, 5, 0, 6, 7])), (0, (#[0, 4, 7, 1, 2, 3, 5, 6], #[0, 3, 4, 5, 1, 6, 7, 2])), (0, (#[0, 4, 1, 7, 2, 3, 5, 6], #[0, 2, 4, 5, 1, 6, 7, 3])), (0, (#[0, 4, 1, 2, 7, 3, 5, 6], #[0, 2, 3, 5, 1, 6, 7, 4])), (0, (#[0, 4, 1, 2, 3, 7, 5, 6], #[0, 2, 3, 4, 1, 6, 7, 5])), (1, (#[0, 5, 1, 2, 3, 4, 7, 6], #[0, 2, 3, 4, 5, 1, 7, 6])), (1, (#[0, 5, 1, 2, 3, 4, 6, 7], #[0, 2, 3, 4, 5, 1, 6, 7])), (0, (#[0, 1, 4, 7, 2, 3, 5, 6], #[0, 1, 4, 5, 2, 6, 7, 3])), (0, (#[0, 1, 4, 2, 7, 3, 5, 6], #[0, 1, 3, 5, 2, 6, 7, 4])), (0, (#[0, 1, 4, 2, 3, 7, 5, 6], #[0, 1, 3, 4, 2, 6, 7, 5])), (1, (#[0, 1, 5, 2, 3, 4, 7, 6], #[0, 1, 3, 4, 5, 2, 7, 6])), (1, (#[0, 1, 5, 2, 3, 4, 6, 7], #[0, 1, 3, 4, 5, 2, 6, 7])), (0, (#[0, 1, 2, 4, 7, 3, 5, 6], #[0, 1, 2, 5, 3, 6, 7, 4])), (0, (#[0, 1, 2, 4, 3, 7, 5, 6], #[0, 1, 2, 4, 3, 6, 7, 5])), (1, (#[0, 1, 2, 5, 3, 4, 7, 6], #[0, 1, 2, 4, 5, 3, 7, 6])), (1, (#[0, 1, 2, 5, 3, 4, 6, 7], #[0, 1, 2, 4, 5, 3, 6, 7])), (0, (#[0, 1, 2, 3, 4, 7, 5, 6], #[0, 1, 2, 3, 4, 6, 7, 5])), (1, (#[0, 1, 2, 3, 5, 4, 7, 6], #[0, 1, 2, 3, 5, 4, 7, 6])), (1, (#[0, 1, 2, 3, 5, 4, 6, 7], #[0, 1, 2, 3, 5, 4, 6, 7])), (1, (#[0, 1, 2, 3, 4, 5, 7, 6], #[0, 1, 2, 3, 4, 5, 7, 6])), (1, (#[0, 1, 2, 3, 4, 5, 6, 7], #[0, 1, 2, 3, 4, 5, 6, 7])), (0, (#[], #[]))]
]

theorem part1_0 : LevelCovers part1_0prev (levels 2) := by
  apply covers_selectNext (indices := [0, 1]) (localNext := part1_0next)
  · exact checkLevel_sound (rows := part1_0rows) (by decide +kernel)
  · decide +kernel

end AndresRezan.ConnectedCensus.EightOrder8
