/- GID: D5/S3/Combinatorics/Graph/Distances/RadialMoore/DegreeFour/ThreeSector
   generality: I
   mirror-B: none(waiver:covered-by-degree-four-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Distances/RadialMoore/DegreeFourRefutation.result; instance=D5/S3/Combinatorics/Graph/Distances/RadialMoore/DegreeFour/Boundary.every_sector_excluded
   digest: Check short-walk exclusion certificates for the listed block choices. -/

module

import all D5.S3.Combinatorics.Graph.Distances.RadialMoore.DegreeFour.Checker

namespace DegreeFour
set_option maxHeartbeats 0
set_option maxRecDepth 10000

set_option cbv.maxSteps 400000
private def sector2placement0 : List PlacedArc := [((0,1),2), ((1,2),0), ((2,0),1)]
private theorem sector2placement0_result : Excluded (placementChoices sector2placement0) :=
  verify_sound (cert := .empty 0) (by cbv)

private def sector2placement1 : List PlacedArc := [((0,1),2), ((1,2),0), ((2,0),3)]
private theorem sector2placement1_result : Excluded (placementChoices sector2placement1) :=
  verify_sound (cert := .empty 0) (by cbv)

private def sector2placement2 : List PlacedArc := [((0,1),2), ((1,2),3), ((2,0),1)]
private theorem sector2placement2_result : Excluded (placementChoices sector2placement2) :=
  verify_sound (cert := .empty 0) (by cbv)

private def sector2placement3 : List PlacedArc := [((0,1),2), ((1,2),3), ((2,0),3)]
private theorem sector2placement3_result : Excluded (placementChoices sector2placement3) :=
  verify_sound (cert := .empty 1) (by cbv)

private def sector2placement4 : List PlacedArc := [((0,1),3), ((1,2),0), ((2,0),1)]
private theorem sector2placement4_result : Excluded (placementChoices sector2placement4) :=
  verify_sound (cert := .empty 0) (by cbv)

private def sector2placement5 : List PlacedArc := [((0,1),3), ((1,2),0), ((2,0),3)]
private theorem sector2placement5_result : Excluded (placementChoices sector2placement5) :=
  verify_sound (cert := .empty 0) (by cbv)

private def sector2placement6 : List PlacedArc := [((0,1),3), ((1,2),3), ((2,0),1)]
private theorem sector2placement6_result : Excluded (placementChoices sector2placement6) :=
  verify_sound (cert := .empty 0) (by cbv)

private def sector2placement7 : List PlacedArc := [((0,1),3), ((1,2),3), ((2,0),3)]
private theorem sector2placement7aaaaaa_excluded : Excluded (pack [84] [84, 98, 140, 161, 266, 273] [164] [84, 98, 140, 161, 266, 273] [76] [82, 138, 145]) :=
  verify_sound (cert := .split 5 0 (.split 1 6 (.split 5 3 (.split 1 7 (.split 3 0 (.split 3 1 (.double 7 8 13 17 13 17 8) (.double 12 7 11 8 15 3 15)) (.double 11 7 12 8 15 3 15)) (.double 7 12 15 17 15 17 12)) (.split 1 7 (.double 7 13 15 17 15 17 13) (.split 3 0 (.split 3 1 (.double 13 7 11 8 15 3 15) (.double 7 8 12 17 12 17 8)) (.double 11 7 13 8 15 3 15)))) (.double 7 11 15 17 15 17 11)) (.split 1 0 (.split 1 3 (.split 3 0 (.split 3 1 (.double 13 7 12 8 15 3 15) (.double 12 7 13 8 15 3 15)) (.double 7 8 11 17 11 17 8)) (.double 6 5 14 1 16 9 11)) (.double 5 6 14 1 16 10 11))) (by decide +kernel)

private theorem sector2placement7aaaaab_excluded : Excluded (pack [98] [84, 98, 140, 161, 266, 273] [164] [84, 98, 140, 161, 266, 273] [76] [82, 138, 145]) :=
  verify_sound (cert := .split 5 0 (.split 1 6 (.split 5 3 (.split 1 7 (.split 3 0 (.split 3 1 (.double 7 8 13 17 13 17 8) (.double 12 7 11 8 15 3 15)) (.double 11 7 12 8 15 3 15)) (.double 7 12 15 17 15 17 12)) (.split 1 7 (.double 7 13 15 17 15 17 13) (.split 3 0 (.split 3 1 (.double 13 7 11 8 15 3 15) (.double 7 8 12 17 12 17 8)) (.double 11 7 13 8 15 3 15)))) (.double 7 11 15 17 15 17 11)) (.split 1 0 (.split 1 3 (.split 3 0 (.split 3 1 (.double 13 7 12 8 15 3 15) (.double 12 7 13 8 15 3 15)) (.double 7 8 11 17 11 17 8)) (.double 6 5 14 1 16 10 11)) (.double 5 6 14 1 16 9 11))) (by decide +kernel)

private theorem sector2placement7aaaaa_excluded : Excluded (pack [84, 98] [84, 98, 140, 161, 266, 273] [164] [84, 98, 140, 161, 266, 273] [76] [82, 138, 145]) :=
  split_excludes 0 1 sector2placement7aaaaaa_excluded sector2placement7aaaaab_excluded

private theorem sector2placement7aaaab_excluded : Excluded (pack [140, 266] [84, 98, 140, 161, 266, 273] [164] [84, 98, 140, 161, 266, 273] [76] [82, 138, 145]) :=
  verify_sound (cert := .double 6 5 8 1 16 17 16) (by decide +kernel)

private theorem sector2placement7aaaa_excluded : Excluded (pack [84, 98, 140, 266] [84, 98, 140, 161, 266, 273] [164] [84, 98, 140, 161, 266, 273] [76] [82, 138, 145]) :=
  split_excludes 0 3 sector2placement7aaaaa_excluded sector2placement7aaaab_excluded

private theorem sector2placement7aaab_excluded : Excluded (pack [161, 273] [84, 98, 140, 161, 266, 273] [164] [84, 98, 140, 161, 266, 273] [76] [82, 138, 145]) :=
  verify_sound (cert := .double 5 6 8 1 16 17 16) (by decide +kernel)

private theorem sector2placement7aaa_excluded : Excluded (pack [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [164] [84, 98, 140, 161, 266, 273] [76] [82, 138, 145]) :=
  split_excludes 0 0 sector2placement7aaaa_excluded sector2placement7aaab_excluded

private theorem sector2placement7aabaaaa_excluded : Excluded (pack [140] [84, 98, 140, 161, 266, 273] [164] [84, 98, 140, 161, 266, 273] [97] [82, 138, 145]) :=
  verify_sound (cert := .split 5 0 (.split 1 6 (.split 5 3 (.split 1 7 (.split 3 2 (.split 3 5 (.double 10 8 13 2 14 17 14) (.double 7 9 13 17 13 17 9)) (.double 8 10 13 2 14 17 14)) (.double 7 12 15 17 15 17 12)) (.split 1 7 (.double 7 13 15 17 15 17 13) (.split 3 1 (.split 3 4 (.double 10 8 12 2 14 17 14) (.double 7 9 12 17 12 17 9)) (.double 8 10 12 2 14 17 14)))) (.double 7 11 15 17 15 17 11)) (.split 1 0 (.split 1 3 (.split 3 0 (.split 3 3 (.double 10 8 11 2 14 17 14) (.double 7 9 11 17 11 17 9)) (.double 8 10 11 2 14 17 14)) (.double 6 5 14 1 16 8 11)) (.double 5 6 14 1 16 10 11))) (by decide +kernel)

private theorem sector2placement7aabaaab_excluded : Excluded (pack [161] [84, 98, 140, 161, 266, 273] [164] [84, 98, 140, 161, 266, 273] [97] [82, 138, 145]) :=
  verify_sound (cert := .split 5 0 (.split 1 6 (.split 5 3 (.split 1 7 (.split 3 2 (.split 3 5 (.double 10 8 13 2 14 17 14) (.double 7 9 13 17 13 17 9)) (.double 8 10 13 2 14 17 14)) (.double 7 12 15 17 15 17 12)) (.split 1 7 (.double 7 13 15 17 15 17 13) (.split 3 1 (.split 3 4 (.double 10 8 12 2 14 17 14) (.double 7 9 12 17 12 17 9)) (.double 8 10 12 2 14 17 14)))) (.double 7 11 15 17 15 17 11)) (.split 1 0 (.split 1 3 (.split 3 0 (.split 3 3 (.double 10 8 11 2 14 17 14) (.double 7 9 11 17 11 17 9)) (.double 8 10 11 2 14 17 14)) (.double 6 5 14 1 16 10 11)) (.double 5 6 14 1 16 8 11))) (by decide +kernel)

private theorem sector2placement7aabaaa_excluded : Excluded (pack [140, 161] [84, 98, 140, 161, 266, 273] [164] [84, 98, 140, 161, 266, 273] [97] [82, 138, 145]) :=
  split_excludes 0 0 sector2placement7aabaaaa_excluded sector2placement7aabaaab_excluded

private theorem sector2placement7aabaab_excluded : Excluded (pack [84, 273] [84, 98, 140, 161, 266, 273] [164] [84, 98, 140, 161, 266, 273] [97] [82, 138, 145]) :=
  verify_sound (cert := .double 6 5 9 1 16 17 16) (by decide +kernel)

private theorem sector2placement7aabaa_excluded : Excluded (pack [84, 140, 161, 273] [84, 98, 140, 161, 266, 273] [164] [84, 98, 140, 161, 266, 273] [97] [82, 138, 145]) :=
  split_excludes 0 4 sector2placement7aabaaa_excluded sector2placement7aabaab_excluded

private theorem sector2placement7aabab_excluded : Excluded (pack [98, 266] [84, 98, 140, 161, 266, 273] [164] [84, 98, 140, 161, 266, 273] [97] [82, 138, 145]) :=
  verify_sound (cert := .double 5 6 9 1 16 17 16) (by decide +kernel)

private theorem sector2placement7aaba_excluded : Excluded (pack [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [164] [84, 98, 140, 161, 266, 273] [97] [82, 138, 145]) :=
  split_excludes 0 1 sector2placement7aabaa_excluded sector2placement7aabab_excluded

private theorem sector2placement7aabbaaa_excluded : Excluded (pack [266] [84, 98, 140, 161, 266, 273] [164] [84, 98, 140, 161, 266, 273] [265] [82, 138, 145]) :=
  verify_sound (cert := .split 5 0 (.split 1 6 (.split 5 3 (.split 1 7 (.split 3 2 (.split 3 5 (.double 7 10 13 17 13 17 10) (.double 9 8 13 2 14 17 14)) (.double 8 9 13 2 14 17 14)) (.double 7 12 15 17 15 17 12)) (.split 1 7 (.double 7 13 15 17 15 17 13) (.split 3 1 (.split 3 4 (.double 7 10 12 17 12 17 10) (.double 9 8 12 2 14 17 14)) (.double 8 9 12 2 14 17 14)))) (.double 7 11 15 17 15 17 11)) (.split 1 0 (.split 1 3 (.split 3 0 (.split 3 3 (.double 7 10 11 17 11 17 10) (.double 9 8 11 2 14 17 14)) (.double 8 9 11 2 14 17 14)) (.double 6 5 14 1 16 8 11)) (.double 5 6 14 1 16 9 11))) (by decide +kernel)

private theorem sector2placement7aabbaab_excluded : Excluded (pack [273] [84, 98, 140, 161, 266, 273] [164] [84, 98, 140, 161, 266, 273] [265] [82, 138, 145]) :=
  verify_sound (cert := .split 5 0 (.split 1 6 (.split 5 3 (.split 1 7 (.split 3 2 (.split 3 5 (.double 7 10 13 17 13 17 10) (.double 9 8 13 2 14 17 14)) (.double 8 9 13 2 14 17 14)) (.double 7 12 15 17 15 17 12)) (.split 1 7 (.double 7 13 15 17 15 17 13) (.split 3 1 (.split 3 4 (.double 7 10 12 17 12 17 10) (.double 9 8 12 2 14 17 14)) (.double 8 9 12 2 14 17 14)))) (.double 7 11 15 17 15 17 11)) (.split 1 0 (.split 1 3 (.split 3 0 (.split 3 3 (.double 7 10 11 17 11 17 10) (.double 9 8 11 2 14 17 14)) (.double 8 9 11 2 14 17 14)) (.double 6 5 14 1 16 9 11)) (.double 5 6 14 1 16 8 11))) (by decide +kernel)

private theorem sector2placement7aabbaa_excluded : Excluded (pack [266, 273] [84, 98, 140, 161, 266, 273] [164] [84, 98, 140, 161, 266, 273] [265] [82, 138, 145]) :=
  split_excludes 0 0 sector2placement7aabbaaa_excluded sector2placement7aabbaab_excluded

private theorem sector2placement7aabbab_excluded : Excluded (pack [98, 161] [84, 98, 140, 161, 266, 273] [164] [84, 98, 140, 161, 266, 273] [265] [82, 138, 145]) :=
  verify_sound (cert := .double 6 5 10 1 16 17 16) (by decide +kernel)

private theorem sector2placement7aabba_excluded : Excluded (pack [98, 161, 266, 273] [84, 98, 140, 161, 266, 273] [164] [84, 98, 140, 161, 266, 273] [265] [82, 138, 145]) :=
  split_excludes 0 5 sector2placement7aabbaa_excluded sector2placement7aabbab_excluded

private theorem sector2placement7aabbb_excluded : Excluded (pack [84, 140] [84, 98, 140, 161, 266, 273] [164] [84, 98, 140, 161, 266, 273] [265] [82, 138, 145]) :=
  verify_sound (cert := .double 5 6 10 1 16 17 16) (by decide +kernel)

private theorem sector2placement7aabb_excluded : Excluded (pack [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [164] [84, 98, 140, 161, 266, 273] [265] [82, 138, 145]) :=
  split_excludes 0 2 sector2placement7aabba_excluded sector2placement7aabbb_excluded

private theorem sector2placement7aab_excluded : Excluded (pack [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [164] [84, 98, 140, 161, 266, 273] [97, 265] [82, 138, 145]) :=
  split_excludes 4 3 sector2placement7aaba_excluded sector2placement7aabb_excluded

private theorem sector2placement7aa_excluded : Excluded (pack [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [164] [84, 98, 140, 161, 266, 273] [76, 97, 265] [82, 138, 145]) :=
  split_excludes 4 0 sector2placement7aaa_excluded sector2placement7aab_excluded

private theorem sector2placement7abaaa_excluded : Excluded (pack [84, 98] [84, 98, 140, 161, 266, 273] [276] [84, 98, 140, 161, 266, 273] [76] [82, 138, 145]) :=
  verify_sound (cert := .double 7 5 8 1 16 17 16) (by decide +kernel)

private theorem sector2placement7abaaba_excluded : Excluded (pack [140] [84, 98, 140, 161, 266, 273] [276] [84, 98, 140, 161, 266, 273] [76] [82, 138, 145]) :=
  verify_sound (cert := .split 5 0 (.split 1 3 (.split 5 3 (.split 1 4 (.split 3 0 (.split 3 1 (.double 6 8 13 17 13 17 8) (.double 12 6 11 8 15 3 15)) (.double 11 6 12 8 15 3 15)) (.double 6 12 15 17 15 17 12)) (.split 1 4 (.double 6 13 15 17 15 17 13) (.split 3 0 (.split 3 1 (.double 13 6 11 8 15 3 15) (.double 6 8 12 17 12 17 8)) (.double 11 6 13 8 15 3 15)))) (.double 6 11 15 17 15 17 11)) (.split 1 0 (.split 1 3 (.double 7 5 14 1 16 9 11) (.split 3 0 (.split 3 1 (.double 13 6 12 8 15 3 15) (.double 12 6 13 8 15 3 15)) (.double 6 8 11 17 11 17 8))) (.double 5 7 14 1 16 10 11))) (by decide +kernel)

private theorem sector2placement7abaabb_excluded : Excluded (pack [266] [84, 98, 140, 161, 266, 273] [276] [84, 98, 140, 161, 266, 273] [76] [82, 138, 145]) :=
  verify_sound (cert := .split 5 0 (.split 1 3 (.split 5 3 (.split 1 4 (.split 3 0 (.split 3 1 (.double 6 8 13 17 13 17 8) (.double 12 6 11 8 15 3 15)) (.double 11 6 12 8 15 3 15)) (.double 6 12 15 17 15 17 12)) (.split 1 4 (.double 6 13 15 17 15 17 13) (.split 3 0 (.split 3 1 (.double 13 6 11 8 15 3 15) (.double 6 8 12 17 12 17 8)) (.double 11 6 13 8 15 3 15)))) (.double 6 11 15 17 15 17 11)) (.split 1 0 (.split 1 3 (.double 7 5 14 1 16 10 11) (.split 3 0 (.split 3 1 (.double 13 6 12 8 15 3 15) (.double 12 6 13 8 15 3 15)) (.double 6 8 11 17 11 17 8))) (.double 5 7 14 1 16 9 11))) (by decide +kernel)

private theorem sector2placement7abaab_excluded : Excluded (pack [140, 266] [84, 98, 140, 161, 266, 273] [276] [84, 98, 140, 161, 266, 273] [76] [82, 138, 145]) :=
  split_excludes 0 1 sector2placement7abaaba_excluded sector2placement7abaabb_excluded

private theorem sector2placement7abaa_excluded : Excluded (pack [84, 98, 140, 266] [84, 98, 140, 161, 266, 273] [276] [84, 98, 140, 161, 266, 273] [76] [82, 138, 145]) :=
  split_excludes 0 3 sector2placement7abaaa_excluded sector2placement7abaab_excluded

private theorem sector2placement7abab_excluded : Excluded (pack [161, 273] [84, 98, 140, 161, 266, 273] [276] [84, 98, 140, 161, 266, 273] [76] [82, 138, 145]) :=
  verify_sound (cert := .double 5 7 8 1 16 17 16) (by decide +kernel)

private theorem sector2placement7aba_excluded : Excluded (pack [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [276] [84, 98, 140, 161, 266, 273] [76] [82, 138, 145]) :=
  split_excludes 0 0 sector2placement7abaa_excluded sector2placement7abab_excluded

private theorem sector2placement7abbaaa_excluded : Excluded (pack [140, 161] [84, 98, 140, 161, 266, 273] [276] [84, 98, 140, 161, 266, 273] [97] [82, 138, 145]) :=
  verify_sound (cert := .double 7 5 9 1 16 17 16) (by decide +kernel)

private theorem sector2placement7abbaaba_excluded : Excluded (pack [84] [84, 98, 140, 161, 266, 273] [276] [84, 98, 140, 161, 266, 273] [97] [82, 138, 145]) :=
  verify_sound (cert := .split 5 0 (.split 1 3 (.split 5 3 (.split 1 4 (.split 3 2 (.split 3 5 (.double 10 8 13 2 14 17 14) (.double 6 9 13 17 13 17 9)) (.double 8 10 13 2 14 17 14)) (.double 6 12 15 17 15 17 12)) (.split 1 4 (.double 6 13 15 17 15 17 13) (.split 3 1 (.split 3 4 (.double 10 8 12 2 14 17 14) (.double 6 9 12 17 12 17 9)) (.double 8 10 12 2 14 17 14)))) (.double 6 11 15 17 15 17 11)) (.split 1 0 (.split 1 3 (.double 7 5 14 1 16 8 11) (.split 3 0 (.split 3 3 (.double 10 8 11 2 14 17 14) (.double 6 9 11 17 11 17 9)) (.double 8 10 11 2 14 17 14))) (.double 5 7 14 1 16 10 11))) (by decide +kernel)

private theorem sector2placement7abbaabb_excluded : Excluded (pack [273] [84, 98, 140, 161, 266, 273] [276] [84, 98, 140, 161, 266, 273] [97] [82, 138, 145]) :=
  verify_sound (cert := .split 5 0 (.split 1 3 (.split 5 3 (.split 1 4 (.split 3 2 (.split 3 5 (.double 10 8 13 2 14 17 14) (.double 6 9 13 17 13 17 9)) (.double 8 10 13 2 14 17 14)) (.double 6 12 15 17 15 17 12)) (.split 1 4 (.double 6 13 15 17 15 17 13) (.split 3 1 (.split 3 4 (.double 10 8 12 2 14 17 14) (.double 6 9 12 17 12 17 9)) (.double 8 10 12 2 14 17 14)))) (.double 6 11 15 17 15 17 11)) (.split 1 0 (.split 1 3 (.double 7 5 14 1 16 10 11) (.split 3 0 (.split 3 3 (.double 10 8 11 2 14 17 14) (.double 6 9 11 17 11 17 9)) (.double 8 10 11 2 14 17 14))) (.double 5 7 14 1 16 8 11))) (by decide +kernel)

private theorem sector2placement7abbaab_excluded : Excluded (pack [84, 273] [84, 98, 140, 161, 266, 273] [276] [84, 98, 140, 161, 266, 273] [97] [82, 138, 145]) :=
  split_excludes 0 0 sector2placement7abbaaba_excluded sector2placement7abbaabb_excluded

private theorem sector2placement7abbaa_excluded : Excluded (pack [84, 140, 161, 273] [84, 98, 140, 161, 266, 273] [276] [84, 98, 140, 161, 266, 273] [97] [82, 138, 145]) :=
  split_excludes 0 4 sector2placement7abbaaa_excluded sector2placement7abbaab_excluded

private theorem sector2placement7abbab_excluded : Excluded (pack [98, 266] [84, 98, 140, 161, 266, 273] [276] [84, 98, 140, 161, 266, 273] [97] [82, 138, 145]) :=
  verify_sound (cert := .double 5 7 9 1 16 17 16) (by decide +kernel)

private theorem sector2placement7abba_excluded : Excluded (pack [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [276] [84, 98, 140, 161, 266, 273] [97] [82, 138, 145]) :=
  split_excludes 0 1 sector2placement7abbaa_excluded sector2placement7abbab_excluded

private theorem sector2placement7abbbaa_excluded : Excluded (pack [266, 273] [84, 98, 140, 161, 266, 273] [276] [84, 98, 140, 161, 266, 273] [265] [82, 138, 145]) :=
  verify_sound (cert := .double 7 5 10 1 16 17 16) (by decide +kernel)

private theorem sector2placement7abbbaba_excluded : Excluded (pack [98] [84, 98, 140, 161, 266, 273] [276] [84, 98, 140, 161, 266, 273] [265] [82, 138, 145]) :=
  verify_sound (cert := .split 5 0 (.split 1 3 (.split 5 3 (.split 1 4 (.split 3 2 (.split 3 5 (.double 6 10 13 17 13 17 10) (.double 9 8 13 2 14 17 14)) (.double 8 9 13 2 14 17 14)) (.double 6 12 15 17 15 17 12)) (.split 1 4 (.double 6 13 15 17 15 17 13) (.split 3 1 (.split 3 4 (.double 6 10 12 17 12 17 10) (.double 9 8 12 2 14 17 14)) (.double 8 9 12 2 14 17 14)))) (.double 6 11 15 17 15 17 11)) (.split 1 0 (.split 1 3 (.double 7 5 14 1 16 8 11) (.split 3 0 (.split 3 3 (.double 6 10 11 17 11 17 10) (.double 9 8 11 2 14 17 14)) (.double 8 9 11 2 14 17 14))) (.double 5 7 14 1 16 9 11))) (by decide +kernel)

private theorem sector2placement7abbbabb_excluded : Excluded (pack [161] [84, 98, 140, 161, 266, 273] [276] [84, 98, 140, 161, 266, 273] [265] [82, 138, 145]) :=
  verify_sound (cert := .split 5 0 (.split 1 3 (.split 5 3 (.split 1 4 (.split 3 2 (.split 3 5 (.double 6 10 13 17 13 17 10) (.double 9 8 13 2 14 17 14)) (.double 8 9 13 2 14 17 14)) (.double 6 12 15 17 15 17 12)) (.split 1 4 (.double 6 13 15 17 15 17 13) (.split 3 1 (.split 3 4 (.double 6 10 12 17 12 17 10) (.double 9 8 12 2 14 17 14)) (.double 8 9 12 2 14 17 14)))) (.double 6 11 15 17 15 17 11)) (.split 1 0 (.split 1 3 (.double 7 5 14 1 16 9 11) (.split 3 0 (.split 3 3 (.double 6 10 11 17 11 17 10) (.double 9 8 11 2 14 17 14)) (.double 8 9 11 2 14 17 14))) (.double 5 7 14 1 16 8 11))) (by decide +kernel)

private theorem sector2placement7abbbab_excluded : Excluded (pack [98, 161] [84, 98, 140, 161, 266, 273] [276] [84, 98, 140, 161, 266, 273] [265] [82, 138, 145]) :=
  split_excludes 0 0 sector2placement7abbbaba_excluded sector2placement7abbbabb_excluded

private theorem sector2placement7abbba_excluded : Excluded (pack [98, 161, 266, 273] [84, 98, 140, 161, 266, 273] [276] [84, 98, 140, 161, 266, 273] [265] [82, 138, 145]) :=
  split_excludes 0 5 sector2placement7abbbaa_excluded sector2placement7abbbab_excluded

private theorem sector2placement7abbbb_excluded : Excluded (pack [84, 140] [84, 98, 140, 161, 266, 273] [276] [84, 98, 140, 161, 266, 273] [265] [82, 138, 145]) :=
  verify_sound (cert := .double 5 7 10 1 16 17 16) (by decide +kernel)

private theorem sector2placement7abbb_excluded : Excluded (pack [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [276] [84, 98, 140, 161, 266, 273] [265] [82, 138, 145]) :=
  split_excludes 0 2 sector2placement7abbba_excluded sector2placement7abbbb_excluded

private theorem sector2placement7abb_excluded : Excluded (pack [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [276] [84, 98, 140, 161, 266, 273] [97, 265] [82, 138, 145]) :=
  split_excludes 4 3 sector2placement7abba_excluded sector2placement7abbb_excluded

private theorem sector2placement7ab_excluded : Excluded (pack [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [276] [84, 98, 140, 161, 266, 273] [76, 97, 265] [82, 138, 145]) :=
  split_excludes 4 0 sector2placement7aba_excluded sector2placement7abb_excluded

private theorem sector2placement7a_excluded : Excluded (pack [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [164, 276] [84, 98, 140, 161, 266, 273] [76, 97, 265] [82, 138, 145]) :=
  split_excludes 2 4 sector2placement7aa_excluded sector2placement7ab_excluded

private theorem sector2placement7baaa_excluded : Excluded (pack [84, 98] [84, 98, 140, 161, 266, 273] [290] [84, 98, 140, 161, 266, 273] [76] [82, 138, 145]) :=
  verify_sound (cert := .double 7 6 8 1 16 17 16) (by decide +kernel)

private theorem sector2placement7baaba_excluded : Excluded (pack [161] [84, 98, 140, 161, 266, 273] [290] [84, 98, 140, 161, 266, 273] [76] [82, 138, 145]) :=
  verify_sound (cert := .split 5 0 (.split 1 0 (.split 5 3 (.split 1 1 (.split 3 0 (.split 3 1 (.double 5 8 13 17 13 17 8) (.double 12 5 11 8 15 3 15)) (.double 11 5 12 8 15 3 15)) (.double 5 12 15 17 15 17 12)) (.split 1 1 (.double 5 13 15 17 15 17 13) (.split 3 0 (.split 3 1 (.double 13 5 11 8 15 3 15) (.double 5 8 12 17 12 17 8)) (.double 11 5 13 8 15 3 15)))) (.double 5 11 15 17 15 17 11)) (.split 1 1 (.split 1 0 (.double 5 13 15 17 15 17 13) (.split 3 0 (.split 3 1 (.double 13 5 12 8 15 3 15) (.double 12 5 13 8 15 3 15)) (.double 5 8 11 17 11 17 8))) (.double 5 12 15 17 15 17 12))) (by decide +kernel)

private theorem sector2placement7baabb_excluded : Excluded (pack [273] [84, 98, 140, 161, 266, 273] [290] [84, 98, 140, 161, 266, 273] [76] [82, 138, 145]) :=
  verify_sound (cert := .split 5 0 (.split 1 0 (.split 5 3 (.split 1 1 (.split 3 0 (.split 3 1 (.double 5 8 13 17 13 17 8) (.double 12 5 11 8 15 3 15)) (.double 11 5 12 8 15 3 15)) (.double 5 12 15 17 15 17 12)) (.split 1 1 (.double 5 13 15 17 15 17 13) (.split 3 0 (.split 3 1 (.double 13 5 11 8 15 3 15) (.double 5 8 12 17 12 17 8)) (.double 11 5 13 8 15 3 15)))) (.double 5 11 15 17 15 17 11)) (.split 1 1 (.split 1 0 (.double 5 13 15 17 15 17 13) (.split 3 0 (.split 3 1 (.double 13 5 12 8 15 3 15) (.double 12 5 13 8 15 3 15)) (.double 5 8 11 17 11 17 8))) (.double 5 12 15 17 15 17 12))) (by decide +kernel)

private theorem sector2placement7baab_excluded : Excluded (pack [161, 273] [84, 98, 140, 161, 266, 273] [290] [84, 98, 140, 161, 266, 273] [76] [82, 138, 145]) :=
  split_excludes 0 4 sector2placement7baaba_excluded sector2placement7baabb_excluded

private theorem sector2placement7baa_excluded : Excluded (pack [84, 98, 161, 273] [84, 98, 140, 161, 266, 273] [290] [84, 98, 140, 161, 266, 273] [76] [82, 138, 145]) :=
  split_excludes 0 0 sector2placement7baaa_excluded sector2placement7baab_excluded

private theorem sector2placement7bab_excluded : Excluded (pack [140, 266] [84, 98, 140, 161, 266, 273] [290] [84, 98, 140, 161, 266, 273] [76] [82, 138, 145]) :=
  verify_sound (cert := .double 6 7 8 1 16 17 16) (by decide +kernel)

private theorem sector2placement7ba_excluded : Excluded (pack [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [290] [84, 98, 140, 161, 266, 273] [76] [82, 138, 145]) :=
  split_excludes 0 3 sector2placement7baa_excluded sector2placement7bab_excluded

private theorem sector2placement7bbaaa_excluded : Excluded (pack [140, 161] [84, 98, 140, 161, 266, 273] [290] [84, 98, 140, 161, 266, 273] [97] [82, 138, 145]) :=
  verify_sound (cert := .double 7 6 9 1 16 17 16) (by decide +kernel)

private theorem sector2placement7bbaaba_excluded : Excluded (pack [98] [84, 98, 140, 161, 266, 273] [290] [84, 98, 140, 161, 266, 273] [97] [82, 138, 145]) :=
  verify_sound (cert := .split 5 0 (.split 1 0 (.split 5 3 (.split 1 1 (.split 3 2 (.split 3 5 (.double 10 8 13 2 14 17 14) (.double 5 9 13 17 13 17 9)) (.double 8 10 13 2 14 17 14)) (.double 5 12 15 17 15 17 12)) (.split 1 1 (.double 5 13 15 17 15 17 13) (.split 3 1 (.split 3 4 (.double 10 8 12 2 14 17 14) (.double 5 9 12 17 12 17 9)) (.double 8 10 12 2 14 17 14)))) (.double 5 11 15 17 15 17 11)) (.split 1 1 (.split 1 0 (.double 5 13 15 17 15 17 13) (.split 3 0 (.split 3 3 (.double 10 8 11 2 14 17 14) (.double 5 9 11 17 11 17 9)) (.double 8 10 11 2 14 17 14))) (.double 5 12 15 17 15 17 12))) (by decide +kernel)

private theorem sector2placement7bbaabb_excluded : Excluded (pack [266] [84, 98, 140, 161, 266, 273] [290] [84, 98, 140, 161, 266, 273] [97] [82, 138, 145]) :=
  verify_sound (cert := .split 5 0 (.split 1 0 (.split 5 3 (.split 1 1 (.split 3 2 (.split 3 5 (.double 10 8 13 2 14 17 14) (.double 5 9 13 17 13 17 9)) (.double 8 10 13 2 14 17 14)) (.double 5 12 15 17 15 17 12)) (.split 1 1 (.double 5 13 15 17 15 17 13) (.split 3 1 (.split 3 4 (.double 10 8 12 2 14 17 14) (.double 5 9 12 17 12 17 9)) (.double 8 10 12 2 14 17 14)))) (.double 5 11 15 17 15 17 11)) (.split 1 1 (.split 1 0 (.double 5 13 15 17 15 17 13) (.split 3 0 (.split 3 3 (.double 10 8 11 2 14 17 14) (.double 5 9 11 17 11 17 9)) (.double 8 10 11 2 14 17 14))) (.double 5 12 15 17 15 17 12))) (by decide +kernel)

private theorem sector2placement7bbaab_excluded : Excluded (pack [98, 266] [84, 98, 140, 161, 266, 273] [290] [84, 98, 140, 161, 266, 273] [97] [82, 138, 145]) :=
  split_excludes 0 3 sector2placement7bbaaba_excluded sector2placement7bbaabb_excluded

private theorem sector2placement7bbaa_excluded : Excluded (pack [98, 140, 161, 266] [84, 98, 140, 161, 266, 273] [290] [84, 98, 140, 161, 266, 273] [97] [82, 138, 145]) :=
  split_excludes 0 1 sector2placement7bbaaa_excluded sector2placement7bbaab_excluded

private theorem sector2placement7bbab_excluded : Excluded (pack [84, 273] [84, 98, 140, 161, 266, 273] [290] [84, 98, 140, 161, 266, 273] [97] [82, 138, 145]) :=
  verify_sound (cert := .double 6 7 9 1 16 17 16) (by decide +kernel)

private theorem sector2placement7bba_excluded : Excluded (pack [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [290] [84, 98, 140, 161, 266, 273] [97] [82, 138, 145]) :=
  split_excludes 0 4 sector2placement7bbaa_excluded sector2placement7bbab_excluded

private theorem sector2placement7bbbaa_excluded : Excluded (pack [266, 273] [84, 98, 140, 161, 266, 273] [290] [84, 98, 140, 161, 266, 273] [265] [82, 138, 145]) :=
  verify_sound (cert := .double 7 6 10 1 16 17 16) (by decide +kernel)

private theorem sector2placement7bbbaba_excluded : Excluded (pack [84] [84, 98, 140, 161, 266, 273] [290] [84, 98, 140, 161, 266, 273] [265] [82, 138, 145]) :=
  verify_sound (cert := .split 5 0 (.split 1 0 (.split 5 3 (.split 1 1 (.split 3 2 (.split 3 5 (.double 5 10 13 17 13 17 10) (.double 9 8 13 2 14 17 14)) (.double 8 9 13 2 14 17 14)) (.double 5 12 15 17 15 17 12)) (.split 1 1 (.double 5 13 15 17 15 17 13) (.split 3 1 (.split 3 4 (.double 5 10 12 17 12 17 10) (.double 9 8 12 2 14 17 14)) (.double 8 9 12 2 14 17 14)))) (.double 5 11 15 17 15 17 11)) (.split 1 1 (.split 1 0 (.double 5 13 15 17 15 17 13) (.split 3 0 (.split 3 3 (.double 5 10 11 17 11 17 10) (.double 9 8 11 2 14 17 14)) (.double 8 9 11 2 14 17 14))) (.double 5 12 15 17 15 17 12))) (by decide +kernel)

private theorem sector2placement7bbbabb_excluded : Excluded (pack [140] [84, 98, 140, 161, 266, 273] [290] [84, 98, 140, 161, 266, 273] [265] [82, 138, 145]) :=
  verify_sound (cert := .split 5 0 (.split 1 0 (.split 5 3 (.split 1 1 (.split 3 2 (.split 3 5 (.double 5 10 13 17 13 17 10) (.double 9 8 13 2 14 17 14)) (.double 8 9 13 2 14 17 14)) (.double 5 12 15 17 15 17 12)) (.split 1 1 (.double 5 13 15 17 15 17 13) (.split 3 1 (.split 3 4 (.double 5 10 12 17 12 17 10) (.double 9 8 12 2 14 17 14)) (.double 8 9 12 2 14 17 14)))) (.double 5 11 15 17 15 17 11)) (.split 1 1 (.split 1 0 (.double 5 13 15 17 15 17 13) (.split 3 0 (.split 3 3 (.double 5 10 11 17 11 17 10) (.double 9 8 11 2 14 17 14)) (.double 8 9 11 2 14 17 14))) (.double 5 12 15 17 15 17 12))) (by decide +kernel)

private theorem sector2placement7bbbab_excluded : Excluded (pack [84, 140] [84, 98, 140, 161, 266, 273] [290] [84, 98, 140, 161, 266, 273] [265] [82, 138, 145]) :=
  split_excludes 0 3 sector2placement7bbbaba_excluded sector2placement7bbbabb_excluded

private theorem sector2placement7bbba_excluded : Excluded (pack [84, 140, 266, 273] [84, 98, 140, 161, 266, 273] [290] [84, 98, 140, 161, 266, 273] [265] [82, 138, 145]) :=
  split_excludes 0 2 sector2placement7bbbaa_excluded sector2placement7bbbab_excluded

private theorem sector2placement7bbbb_excluded : Excluded (pack [98, 161] [84, 98, 140, 161, 266, 273] [290] [84, 98, 140, 161, 266, 273] [265] [82, 138, 145]) :=
  verify_sound (cert := .double 6 7 10 1 16 17 16) (by decide +kernel)

private theorem sector2placement7bbb_excluded : Excluded (pack [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [290] [84, 98, 140, 161, 266, 273] [265] [82, 138, 145]) :=
  split_excludes 0 5 sector2placement7bbba_excluded sector2placement7bbbb_excluded

private theorem sector2placement7bb_excluded : Excluded (pack [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [290] [84, 98, 140, 161, 266, 273] [97, 265] [82, 138, 145]) :=
  split_excludes 4 3 sector2placement7bba_excluded sector2placement7bbb_excluded

private theorem sector2placement7b_excluded : Excluded (pack [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [290] [84, 98, 140, 161, 266, 273] [76, 97, 265] [82, 138, 145]) :=
  split_excludes 4 0 sector2placement7ba_excluded sector2placement7bb_excluded

private theorem sector2placement7_excluded : Excluded (pack [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [164, 276, 290] [84, 98, 140, 161, 266, 273] [76, 97, 265] [82, 138, 145]) :=
  split_excludes 2 1 sector2placement7a_excluded sector2placement7b_excluded

private theorem sector2placement7_result : Excluded (placementChoices sector2placement7) := by
  have hc : placementChoices sector2placement7 = (pack [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [164, 276, 290] [84, 98, 140, 161, 266, 273] [76, 97, 265] [82, 138, 145]) := by
    funext k
    fin_cases k <;> cbv
  rw [hc]
  exact sector2placement7_excluded

theorem sector2_excluded {p : List PlacedArc} (hp : p ∈ place (sector 2)) :
    Excluded (placementChoices p) := by
  have enum : place (sector 2) = [sector2placement0, sector2placement1, sector2placement2, sector2placement3, sector2placement4, sector2placement5, sector2placement6, sector2placement7] := by decide +kernel
  rw [enum] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact sector2placement0_result
  · exact sector2placement1_result
  · exact sector2placement2_result
  · exact sector2placement3_result
  · exact sector2placement4_result
  · exact sector2placement5_result
  · exact sector2placement6_result
  · exact sector2placement7_result

end DegreeFour
