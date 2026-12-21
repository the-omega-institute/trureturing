/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/Orbit4Completion600To1815
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Prove strict scores on the entire tail of the ordered four-core representative list. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.Orbit4StrictAt600To672
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.Orbit4StrictAt672To744
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.Orbit4StrictAt744To816
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.Orbit4StrictAt816To888
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.Orbit4StrictAt888To960
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.Orbit4StrictAt960To1032
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.Orbit4StrictAt1032To1104
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.Orbit4StrictAt1104To1176
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.Orbit4StrictAt1176To1248
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.Orbit4StrictAt1248To1320
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.Orbit4StrictAt1320To1392
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.Orbit4StrictAt1392To1464
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.Orbit4StrictAt1464To1536
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.Orbit4StrictAt1536To1608
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.Orbit4StrictAt1608To1680
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.Orbit4StrictAt1680To1752
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.Orbit4StrictAt1752To1815

open MostafaFinal

namespace MostafaFourCore

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem scores600To1815 :
    ScoresOnRange 4 MostafaK4Gap.exportedKeys4 600 1215 :=
  scoresOnRange_append Orbit4StrictAt600To672.strictBlock <|
  scoresOnRange_append Orbit4StrictAt672To744.strictBlock <|
  scoresOnRange_append Orbit4StrictAt744To816.strictBlock <|
  scoresOnRange_append Orbit4StrictAt816To888.strictBlock <|
  scoresOnRange_append Orbit4StrictAt888To960.strictBlock <|
  scoresOnRange_append Orbit4StrictAt960To1032.strictBlock <|
  scoresOnRange_append Orbit4StrictAt1032To1104.strictBlock <|
  scoresOnRange_append Orbit4StrictAt1104To1176.strictBlock <|
  scoresOnRange_append Orbit4StrictAt1176To1248.strictBlock <|
  scoresOnRange_append Orbit4StrictAt1248To1320.strictBlock <|
  scoresOnRange_append Orbit4StrictAt1320To1392.strictBlock <|
  scoresOnRange_append Orbit4StrictAt1392To1464.strictBlock <|
  scoresOnRange_append Orbit4StrictAt1464To1536.strictBlock <|
  scoresOnRange_append Orbit4StrictAt1536To1608.strictBlock <|
  scoresOnRange_append Orbit4StrictAt1608To1680.strictBlock <|
  scoresOnRange_append Orbit4StrictAt1680To1752.strictBlock <|
  Orbit4StrictAt1752To1815.strictBlock

/-- Strict scores on every connected decoding of a four-core key after index 599. -/
theorem scores4_tail : ScoresOn 4 (MostafaK4Gap.exportedKeys4.drop 600) := by
  have hlength : (MostafaK4Gap.exportedKeys4.drop 600).length = 1215 := by
    rw [List.length_drop, MostafaK4Gap.exportedKeys4_length]
  have htake : (MostafaK4Gap.exportedKeys4.drop 600).take 1215 =
      MostafaK4Gap.exportedKeys4.drop 600 := by
    rw [← hlength, List.take_length]
  have hs := scores600To1815
  unfold ScoresOnRange at hs
  rwa [htake] at hs

end MostafaFourCore
