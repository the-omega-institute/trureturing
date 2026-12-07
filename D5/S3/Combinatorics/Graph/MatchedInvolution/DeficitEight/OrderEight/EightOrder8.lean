/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderEight/EightOrder8
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderEight/EightOrder8
   mirror-E: none(waiver:deficit-eight-mathematical-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.paper_deficit_eight; instance=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderEight/EightOrder8.steps
   digest: Checked edge insertion and relabeling cover the next class representatives at the indicated order. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderEight.EightOrder8Step0Part0
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderEight.EightOrder8Step1Part0
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderEight.EightOrder8Step2Part0
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderEight.EightOrder8Step3Part0
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderEight.EightOrder8Step4Part0
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderEight.EightOrder8Step5Part0
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderEight.EightOrder8Step5Part1
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderEight.EightOrder8Step6Part0
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderEight.EightOrder8Step6Part1
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderEight.EightOrder8Step6Part2
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderEight.EightOrder8Step6Part3
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderEight.EightOrder8Step7Part0
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderEight.EightOrder8Step7Part1
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderEight.EightOrder8Step7Part2
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderEight.EightOrder8Step7Part3
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderEight.EightOrder8Step7Part4
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderEight.EightOrder8Step7Part5
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderEight.EightOrder8Step7Part6
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderEight.EightOrder8Step7Part7
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderEight.EightOrder8Terminal

namespace AndresRezan.ConnectedCensus.EightOrder8

private theorem step0 : LevelCovers (levels 0) (levels 1) := by
  exact part0_0

private theorem step1 : LevelCovers (levels 1) (levels 2) := by
  exact part1_0

private theorem step2 : LevelCovers (levels 2) (levels 3) := by
  exact part2_0

private theorem step3 : LevelCovers (levels 3) (levels 4) := by
  exact covers_append part3_0 (part3_4)

private theorem step4 : LevelCovers (levels 4) (levels 5) := by
  exact covers_append part4_0 (covers_append part4_4 (part4_8))

private theorem step5 : LevelCovers (levels 5) (levels 6) := by
  exact covers_append part5_0 (covers_append part5_4 (covers_append part5_8 (covers_append part5_12 (covers_append part5_16 (part5_20)))))

private theorem step6 : LevelCovers (levels 6) (levels 7) := by
  exact covers_append part6_0 (covers_append part6_4 (covers_append part6_8 (covers_append part6_12 (covers_append part6_16 (covers_append part6_20 (covers_append part6_24 (covers_append part6_28 (covers_append part6_32 (covers_append part6_36 (covers_append part6_40 (covers_append part6_44 (covers_append part6_48 (part6_52)))))))))))))

private theorem step7 : LevelCovers (levels 7) (levels 8) := by
  exact covers_append part7_0 (covers_append part7_4 (covers_append part7_8 (covers_append part7_12 (covers_append part7_16 (covers_append part7_20 (covers_append part7_24 (covers_append part7_28 (covers_append part7_32 (covers_append part7_36 (covers_append part7_40 (covers_append part7_44 (covers_append part7_48 (covers_append part7_52 (covers_append part7_56 (covers_append part7_60 (covers_append part7_64 (covers_append part7_68 (covers_append part7_72 (covers_append part7_76 (covers_append part7_80 (covers_append part7_84 (covers_append part7_88 (covers_append part7_92 (covers_append part7_96 (covers_append part7_100 (covers_append part7_104 (covers_append part7_108 (part7_112))))))))))))))))))))))))))))

theorem steps (j : ℕ) (hj : j < 8) : LevelCovers (levels j) (levels (j+1)) := by
  interval_cases j <;> first | exact step0 | exact step1 | exact step2 | exact step3 | exact step4 | exact step5 | exact step6 | exact step7

end AndresRezan.ConnectedCensus.EightOrder8
