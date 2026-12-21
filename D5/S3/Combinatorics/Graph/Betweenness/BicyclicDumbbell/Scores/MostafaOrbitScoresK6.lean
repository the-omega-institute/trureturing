/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/MostafaOrbitScoresK6
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/MostafaOrbitScoresK6
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Establish the strict score obligation on all 125 six-core representative keys. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.KeyAudit6
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.ScoreListAssembly
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreSix.ScoreK6From0000To0005
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreSix.ScoreK6From0005To0010
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreSix.ScoreK6From0010To0015
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreSix.ScoreK6From0015To0020
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreSix.ScoreK6From0020To0025
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreSix.ScoreK6From0025To0030
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreSix.ScoreK6From0030To0035
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreSix.ScoreK6From0035To0040
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreSix.ScoreK6From0040To0045
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreSix.ScoreK6From0045To0050
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreSix.ScoreK6From0050To0055
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreSix.ScoreK6From0055To0060
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreSix.ScoreK6From0060To0065
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreSix.ScoreK6From0065To0070
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreSix.ScoreK6From0070To0075
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreSix.ScoreK6From0075To0080
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreSix.ScoreK6From0080To0085
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreSix.ScoreK6From0085To0090
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreSix.ScoreK6From0090To0095
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreSix.ScoreK6From0095To0100
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreSix.ScoreK6From0100To0105
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreSix.ScoreK6From0105To0110
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreSix.ScoreK6From0110To0115
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreSix.ScoreK6From0115To0120
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreSix.ScoreK6From0120To0125

open MostafaLeaf MostafaSubdivision MostafaPerfectReversal
set_option maxRecDepth 40000
set_option maxHeartbeats 0

namespace MostafaOrbitScores

def exportedKeys6 : List (List Nat) := [
  [32, 288, 560, 832, 848, 1104, 1108],
  [32, 288, 560, 832, 848, 1105, 1107],
  [32, 288, 560, 832, 848, 1106, 1106],
  [32, 288, 560, 832, 849, 1104, 1107],
  [32, 288, 560, 832, 849, 1105, 1106],
  [32, 288, 560, 832, 850, 1104, 1106],
  [32, 288, 560, 832, 850, 1105, 1105],
  [32, 288, 560, 833, 849, 1104, 1106],
  [32, 288, 560, 833, 849, 1105, 1105],
  [32, 288, 561, 832, 848, 1104, 1107],
  [32, 288, 561, 832, 848, 1105, 1106],
  [32, 288, 561, 832, 849, 1104, 1106],
  [32, 288, 561, 832, 849, 1105, 1105],
  [32, 288, 562, 832, 848, 1104, 1106],
  [32, 288, 562, 832, 848, 1105, 1105],
  [32, 289, 560, 832, 848, 1104, 1107],
  [32, 289, 560, 832, 848, 1105, 1106],
  [32, 289, 560, 832, 849, 1104, 1106],
  [32, 289, 560, 832, 849, 1105, 1105],
  [32, 289, 561, 832, 848, 1104, 1106],
  [32, 289, 561, 832, 848, 1105, 1105],
  [32, 290, 560, 832, 848, 1104, 1106],
  [32, 290, 560, 832, 848, 1105, 1105],
  [33, 289, 560, 832, 848, 1104, 1106],
  [33, 289, 560, 832, 848, 1105, 1105],
  [32, 304, 560, 576, 832, 1104, 1364],
  [32, 304, 560, 576, 832, 1105, 1363],
  [32, 304, 560, 576, 833, 1104, 1363],
  [32, 304, 561, 576, 832, 1104, 1363],
  [32, 305, 560, 576, 832, 1104, 1363],
  [32, 304, 560, 576, 848, 1104, 1108],
  [32, 304, 560, 576, 848, 1105, 1107],
  [32, 304, 560, 576, 848, 1106, 1106],
  [32, 304, 560, 576, 849, 1104, 1107],
  [32, 304, 560, 576, 849, 1105, 1106],
  [32, 304, 560, 576, 850, 1104, 1106],
  [32, 304, 560, 576, 850, 1105, 1105],
  [32, 304, 560, 577, 849, 1104, 1106],
  [32, 304, 560, 577, 849, 1105, 1105],
  [32, 304, 561, 576, 848, 1104, 1107],
  [32, 304, 561, 576, 848, 1105, 1106],
  [32, 304, 561, 576, 849, 1104, 1106],
  [32, 304, 561, 576, 849, 1105, 1105],
  [32, 304, 562, 576, 848, 1104, 1106],
  [32, 304, 562, 576, 848, 1105, 1105],
  [32, 305, 560, 576, 848, 1104, 1107],
  [32, 305, 560, 576, 848, 1105, 1106],
  [32, 305, 560, 576, 849, 1104, 1106],
  [32, 305, 560, 576, 849, 1105, 1105],
  [32, 305, 560, 577, 848, 1104, 1106],
  [32, 305, 560, 577, 848, 1105, 1105],
  [32, 305, 561, 576, 848, 1104, 1106],
  [32, 305, 561, 576, 848, 1105, 1105],
  [32, 306, 560, 576, 848, 1104, 1106],
  [32, 306, 560, 576, 848, 1105, 1105],
  [33, 305, 560, 576, 848, 1104, 1106],
  [33, 305, 560, 576, 848, 1105, 1105],
  [32, 304, 576, 578, 848, 850, 1104],
  [32, 304, 576, 578, 849, 849, 1104],
  [32, 304, 577, 577, 849, 849, 1104],
  [32, 304, 576, 592, 832, 848, 1108],
  [32, 304, 576, 592, 832, 849, 1107],
  [32, 304, 576, 592, 832, 850, 1106],
  [32, 304, 576, 592, 832, 851, 1105],
  [32, 304, 576, 592, 832, 852, 1104],
  [32, 304, 576, 592, 833, 849, 1106],
  [32, 304, 576, 592, 833, 850, 1105],
  [32, 304, 576, 592, 833, 851, 1104],
  [32, 304, 576, 592, 834, 850, 1104],
  [32, 304, 576, 593, 832, 849, 1106],
  [32, 304, 576, 593, 832, 850, 1105],
  [32, 304, 576, 593, 832, 851, 1104],
  [32, 304, 576, 593, 833, 848, 1106],
  [32, 304, 576, 593, 833, 849, 1105],
  [32, 304, 576, 593, 833, 850, 1104],
  [32, 304, 576, 593, 834, 848, 1105],
  [32, 304, 576, 593, 834, 849, 1104],
  [32, 304, 576, 593, 835, 848, 1104],
  [32, 304, 576, 594, 832, 850, 1104],
  [32, 304, 576, 594, 833, 849, 1104],
  [32, 304, 576, 594, 834, 848, 1104],
  [32, 304, 577, 593, 833, 849, 1104],
  [32, 305, 576, 592, 832, 848, 1107],
  [32, 305, 576, 592, 832, 849, 1106],
  [32, 305, 576, 592, 832, 850, 1105],
  [32, 305, 576, 592, 832, 851, 1104],
  [32, 305, 576, 592, 833, 849, 1105],
  [32, 305, 576, 592, 833, 850, 1104],
  [32, 305, 576, 593, 832, 848, 1106],
  [32, 305, 576, 593, 832, 849, 1105],
  [32, 305, 576, 593, 832, 850, 1104],
  [32, 305, 576, 593, 833, 848, 1105],
  [32, 305, 576, 593, 833, 849, 1104],
  [32, 305, 576, 593, 834, 848, 1104],
  [32, 305, 576, 594, 832, 848, 1105],
  [32, 305, 576, 594, 832, 849, 1104],
  [32, 305, 576, 594, 833, 848, 1104],
  [32, 305, 576, 595, 832, 848, 1104],
  [32, 305, 577, 593, 832, 848, 1105],
  [32, 305, 577, 593, 832, 849, 1104],
  [32, 305, 577, 594, 832, 848, 1104],
  [32, 306, 576, 592, 832, 848, 1106],
  [32, 306, 576, 592, 832, 849, 1105],
  [32, 306, 576, 592, 832, 850, 1104],
  [32, 306, 576, 592, 833, 849, 1104],
  [32, 306, 576, 593, 832, 848, 1105],
  [32, 306, 576, 593, 832, 849, 1104],
  [32, 306, 576, 593, 833, 848, 1104],
  [32, 306, 576, 594, 832, 848, 1104],
  [32, 306, 577, 593, 832, 848, 1104],
  [32, 307, 576, 592, 832, 848, 1105],
  [32, 307, 576, 592, 832, 849, 1104],
  [32, 307, 576, 593, 832, 848, 1104],
  [32, 308, 576, 592, 832, 848, 1104],
  [33, 305, 576, 592, 832, 848, 1106],
  [33, 305, 576, 592, 832, 849, 1105],
  [33, 305, 576, 592, 832, 850, 1104],
  [33, 305, 576, 592, 833, 849, 1104],
  [33, 305, 576, 593, 832, 849, 1104],
  [33, 305, 576, 593, 833, 848, 1104],
  [33, 306, 576, 592, 832, 848, 1105],
  [33, 306, 576, 592, 832, 849, 1104],
  [33, 306, 576, 593, 832, 848, 1104],
  [33, 307, 576, 592, 832, 848, 1104],
  [34, 306, 576, 592, 832, 848, 1104],
]

private theorem partition6 :
    exportedKeys6 =
    ScoreK6From0000To0005.keys ++
    ScoreK6From0005To0010.keys ++
    ScoreK6From0010To0015.keys ++
    ScoreK6From0015To0020.keys ++
    ScoreK6From0020To0025.keys ++
    ScoreK6From0025To0030.keys ++
    ScoreK6From0030To0035.keys ++
    ScoreK6From0035To0040.keys ++
    ScoreK6From0040To0045.keys ++
    ScoreK6From0045To0050.keys ++
    ScoreK6From0050To0055.keys ++
    ScoreK6From0055To0060.keys ++
    ScoreK6From0060To0065.keys ++
    ScoreK6From0065To0070.keys ++
    ScoreK6From0070To0075.keys ++
    ScoreK6From0075To0080.keys ++
    ScoreK6From0080To0085.keys ++
    ScoreK6From0085To0090.keys ++
    ScoreK6From0090To0095.keys ++
    ScoreK6From0095To0100.keys ++
    ScoreK6From0100To0105.keys ++
    ScoreK6From0105To0110.keys ++
    ScoreK6From0110To0115.keys ++
    ScoreK6From0115To0120.keys ++
    ScoreK6From0120To0125.keys := rfl


theorem all_strict6 : MostafaFinal.ScoresOn 6 exportedKeys6 := by
  rw [partition6]
  simp only [MostafaFinal.scoresOn_append,
    ScoreK6From0000To0005.all_strict,
    ScoreK6From0005To0010.all_strict,
    ScoreK6From0010To0015.all_strict,
    ScoreK6From0015To0020.all_strict,
    ScoreK6From0020To0025.all_strict,
    ScoreK6From0025To0030.all_strict,
    ScoreK6From0030To0035.all_strict,
    ScoreK6From0035To0040.all_strict,
    ScoreK6From0040To0045.all_strict,
    ScoreK6From0045To0050.all_strict,
    ScoreK6From0050To0055.all_strict,
    ScoreK6From0055To0060.all_strict,
    ScoreK6From0060To0065.all_strict,
    ScoreK6From0065To0070.all_strict,
    ScoreK6From0070To0075.all_strict,
    ScoreK6From0075To0080.all_strict,
    ScoreK6From0080To0085.all_strict,
    ScoreK6From0085To0090.all_strict,
    ScoreK6From0090To0095.all_strict,
    ScoreK6From0095To0100.all_strict,
    ScoreK6From0100To0105.all_strict,
    ScoreK6From0105To0110.all_strict,
    ScoreK6From0110To0115.all_strict,
    ScoreK6From0115To0120.all_strict,
    ScoreK6From0120To0125.all_strict,
    and_self]

private def keyLE (a b : List Nat) : Bool := !(b.lex a)

theorem exportedKeys6_perm_packedInputKeys6 :
    exportedKeys6.Perm MostafaLeaf.packedInputKeys6 := by
  have heq :
      exportedKeys6.mergeSort keyLE = MostafaLeaf.packedInputKeys6.mergeSort keyLE := by
    apply beq_iff_eq.mp
    set_option cbv.maxSteps 1000000 in
    cbv
  have hp := List.mergeSort_perm MostafaLeaf.packedInputKeys6 keyLE
  rw [← heq] at hp
  exact (List.mergeSort_perm exportedKeys6 keyLE).symm.trans hp

theorem packed_scores6 : MostafaFinal.ScoresOn 6 MostafaLeaf.packedInputKeys6 :=
  (MostafaFinal.scoresOn_perm exportedKeys6_perm_packedInputKeys6).mp all_strict6

end MostafaOrbitScores
