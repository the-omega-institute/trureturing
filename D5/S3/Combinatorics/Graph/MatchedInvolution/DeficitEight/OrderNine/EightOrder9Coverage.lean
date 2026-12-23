/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderNine/EightOrder9Coverage
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderNine/EightOrder9Coverage
   mirror-E: none(waiver:deficit-eight-mathematical-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.paper_deficit_eight; instance=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderNine/EightOrder9Coverage.coverageSteps
   digest: Checked edge insertion and relabeling cover the next class representatives at the indicated order. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderNine.EightOrder9Step0Part0
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderNine.EightOrder9Step1Part0
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderNine.EightOrder9Step2Part0
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderNine.EightOrder9Step3Part0
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderNine.EightOrder9Step4Part0
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderNine.EightOrder9Step5Part0
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderNine.EightOrder9Step5Part1
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderNine.EightOrder9Step6Part0
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderNine.EightOrder9Step6Part1
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderNine.EightOrder9Step6Part2
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderNine.EightOrder9Step6Part3
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderNine.EightOrder9Step7Part0
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderNine.EightOrder9Step7Part1
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderNine.EightOrder9Step7Part2
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderNine.EightOrder9Step7Part3
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderNine.EightOrder9Step7Part4
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderNine.EightOrder9Step7Part5
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderNine.EightOrder9Step7Part6
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderNine.EightOrder9Step7Part7
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderNine.EightOrder9Step7Part8
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderNine.EightOrder9Step7Part9

namespace AndresRezan.ConnectedCensus.EightOrder9

private theorem coverageStep0 : LevelCovers (levels 0) (levels 1) := by
  exact part0_0

private theorem coverageStep1 : LevelCovers (levels 1) (levels 2) := by
  exact part1_0

private theorem coverageStep2 : LevelCovers (levels 2) (levels 3) := by
  exact part2_0

private theorem coverageStep3 : LevelCovers (levels 3) (levels 4) := by
  exact covers_append part3_0 (part3_4)

private theorem coverageStep4 : LevelCovers (levels 4) (levels 5) := by
  exact covers_append part4_0 (covers_append part4_4 (part4_8))

private theorem coverageStep5 : LevelCovers (levels 5) (levels 6) := by
  exact covers_append part5_0 (covers_append part5_4 (covers_append part5_8 (covers_append part5_12 (covers_append part5_16 (covers_append part5_20 (part5_24))))))

private theorem coverageStep6 : LevelCovers (levels 6) (levels 7) := by
  exact covers_append part6_0 (covers_append part6_4 (covers_append part6_8 (covers_append part6_12 (covers_append part6_16 (covers_append part6_20 (covers_append part6_24 (covers_append part6_28 (covers_append part6_32 (covers_append part6_36 (covers_append part6_40 (covers_append part6_44 (covers_append part6_48 (covers_append part6_52 (covers_append part6_56 (part6_60)))))))))))))))

private theorem coverageStep7 : LevelCovers (levels 7) (levels 8) := by
  exact covers_append part7_0 (covers_append part7_4 (covers_append part7_8 (covers_append part7_12 (covers_append part7_16 (covers_append part7_20 (covers_append part7_24 (covers_append part7_28 (covers_append part7_32 (covers_append part7_36 (covers_append part7_40 (covers_append part7_44 (covers_append part7_48 (covers_append part7_52 (covers_append part7_56 (covers_append part7_60 (covers_append part7_64 (covers_append part7_68 (covers_append part7_72 (covers_append part7_76 (covers_append part7_80 (covers_append part7_84 (covers_append part7_88 (covers_append part7_92 (covers_append part7_96 (covers_append part7_100 (covers_append part7_104 (covers_append part7_108 (covers_append part7_112 (covers_append part7_116 (covers_append part7_120 (covers_append part7_124 (covers_append part7_128 (covers_append part7_132 (covers_append part7_136 (covers_append part7_140 (part7_144))))))))))))))))))))))))))))))))))))

theorem coverageSteps (j : ℕ) (hj : j < 8) : LevelCovers (levels j) (levels (j+1)) := by
  interval_cases j <;> first | exact coverageStep0 | exact coverageStep1 | exact coverageStep2 | exact coverageStep3 | exact coverageStep4 | exact coverageStep5 | exact coverageStep6 | exact coverageStep7


end AndresRezan.ConnectedCensus.EightOrder9
