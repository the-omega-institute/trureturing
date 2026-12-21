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

open MostafaFinal MostafaFourCore

/-- Assemble the suffix proof at its use site from ordered blocks of compact witnesses. -/
macro "mostafaFourCoreTailScores" : term =>
  `(show ScoresOn 4 (MostafaK4Gap.exportedKeys4.drop 600) from by
      have hlength : (MostafaK4Gap.exportedKeys4.drop 600).length = 1215 := by
        rw [List.length_drop, MostafaK4Gap.exportedKeys4_length]
      have htake : (MostafaK4Gap.exportedKeys4.drop 600).take 1215 =
          MostafaK4Gap.exportedKeys4.drop 600 := by
        rw [← hlength, List.take_length]
      have hs : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 600 1215 :=
          scoresOnRange_append (start := 600) (a := 72) (b := 1143) mostafaFourCoreBlock600 <|
          scoresOnRange_append (start := 672) (a := 72) (b := 1071) mostafaFourCoreBlock672 <|
          scoresOnRange_append (start := 744) (a := 72) (b := 999) mostafaFourCoreBlock744 <|
          scoresOnRange_append (start := 816) (a := 72) (b := 927) mostafaFourCoreBlock816 <|
          scoresOnRange_append (start := 888) (a := 72) (b := 855) mostafaFourCoreBlock888 <|
          scoresOnRange_append (start := 960) (a := 72) (b := 783) mostafaFourCoreBlock960 <|
          scoresOnRange_append (start := 1032) (a := 72) (b := 711) mostafaFourCoreBlock1032 <|
          scoresOnRange_append (start := 1104) (a := 72) (b := 639) mostafaFourCoreBlock1104 <|
          scoresOnRange_append (start := 1176) (a := 72) (b := 567) mostafaFourCoreBlock1176 <|
          scoresOnRange_append (start := 1248) (a := 72) (b := 495) mostafaFourCoreBlock1248 <|
          scoresOnRange_append (start := 1320) (a := 72) (b := 423) mostafaFourCoreBlock1320 <|
          scoresOnRange_append (start := 1392) (a := 72) (b := 351) mostafaFourCoreBlock1392 <|
          scoresOnRange_append (start := 1464) (a := 72) (b := 279) mostafaFourCoreBlock1464 <|
          scoresOnRange_append (start := 1536) (a := 72) (b := 207) mostafaFourCoreBlock1536 <|
          scoresOnRange_append (start := 1608) (a := 72) (b := 135) mostafaFourCoreBlock1608 <|
          scoresOnRange_append (start := 1680) (a := 72) (b := 63) mostafaFourCoreBlock1680 <|
          mostafaFourCoreBlock1752
      unfold ScoresOnRange at hs
      rwa [htake] at hs)
