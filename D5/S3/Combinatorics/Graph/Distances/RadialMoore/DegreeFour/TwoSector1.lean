/- GID: D5/S3/Combinatorics/Graph/Distances/RadialMoore/DegreeFour/TwoSector1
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
private def sector1placement0 : List PlacedArc := [((0,1),2), ((1,0),2)]
private theorem sector1placement0aaaaaa_excluded : Excluded (pack [140] [148] [84, 98, 140, 266] [76] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 2 4 (.split 2 1 (.split 4 0 (.split 5 1 (.split 5 0 (.double 10 9 16 2 11 5 11) (.split 4 3 (.double 10 9 11 2 11 17 14) (.double 9 10 11 2 11 17 14))) (.double 7 6 11 1 12 9 15)) (.double 6 7 8 1 12 17 14)) (.split 4 7 (.split 5 1 (.split 5 4 (.double 5 13 15 17 15 17 13) (.split 4 1 (.double 7 6 15 1 12 9 12) (.double 6 7 15 1 12 8 12))) (.double 10 9 15 2 11 5 11)) (.double 5 10 15 17 15 17 10))) (.split 4 1 (.split 5 0 (.split 5 1 (.double 10 9 16 2 11 5 11) (.split 4 4 (.double 10 9 11 2 11 17 15) (.double 9 10 11 2 11 17 15))) (.double 7 6 11 1 12 9 14)) (.double 6 7 8 1 12 17 15))) (by decide +kernel)

private theorem sector1placement0aaaaab_excluded : Excluded (pack [140] [148] [161, 273] [76] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 6 (.split 5 0 (.split 5 3 (.double 5 13 14 17 14 17 13) (.split 4 0 (.double 7 6 14 1 12 9 12) (.double 6 7 14 1 12 8 12))) (.double 10 9 14 2 11 5 11)) (.double 5 10 14 17 14 17 10)) (by decide +kernel)

private theorem sector1placement0aaaaa_excluded : Excluded (pack [140] [148] [84, 98, 140, 161, 266, 273] [76] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector1placement0aaaaaa_excluded sector1placement0aaaaab_excluded

private theorem sector1placement0aaaabaa_excluded : Excluded (pack [98] [148] [84, 98, 140, 266] [76] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 2 4 (.split 2 1 (.split 4 1 (.split 5 0 (.split 5 1 (.double 9 10 16 2 11 5 11) (.split 4 4 (.double 10 9 11 2 11 17 15) (.double 9 10 11 2 11 17 15))) (.double 6 7 11 1 12 10 14)) (.double 7 6 8 1 12 17 15)) (.split 4 4 (.split 5 1 (.split 5 4 (.double 5 13 15 17 15 17 13) (.split 4 1 (.double 6 7 15 1 12 10 12) (.double 7 6 15 1 12 8 12))) (.double 9 10 15 2 11 5 11)) (.double 5 9 15 17 15 17 9))) (.split 4 0 (.split 5 1 (.split 5 0 (.double 9 10 16 2 11 5 11) (.split 4 3 (.double 10 9 11 2 11 17 14) (.double 9 10 11 2 11 17 14))) (.double 6 7 11 1 12 10 15)) (.double 7 6 8 1 12 17 14))) (by decide +kernel)

private theorem sector1placement0aaaabab_excluded : Excluded (pack [98] [148] [161, 273] [76] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 3 (.split 5 0 (.split 5 3 (.double 5 13 14 17 14 17 13) (.split 4 0 (.double 6 7 14 1 12 10 12) (.double 7 6 14 1 12 8 12))) (.double 9 10 14 2 11 5 11)) (.double 5 9 14 17 14 17 9)) (by decide +kernel)

private theorem sector1placement0aaaaba_excluded : Excluded (pack [98] [148] [84, 98, 140, 161, 266, 273] [76] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector1placement0aaaabaa_excluded sector1placement0aaaabab_excluded

private theorem sector1placement0aaaabba_excluded : Excluded (pack [266] [148] [84, 98, 140, 266] [76] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 2 4 (.split 2 1 (.split 4 0 (.split 5 1 (.split 5 0 (.double 9 10 16 2 11 5 11) (.split 4 3 (.double 10 9 11 2 11 17 14) (.double 9 10 11 2 11 17 14))) (.double 7 6 11 1 12 10 15)) (.double 6 7 8 1 12 17 14)) (.split 4 4 (.split 5 1 (.split 5 4 (.double 5 13 15 17 15 17 13) (.split 4 1 (.double 7 6 15 1 12 10 12) (.double 6 7 15 1 12 8 12))) (.double 9 10 15 2 11 5 11)) (.double 5 9 15 17 15 17 9))) (.split 4 1 (.split 5 0 (.split 5 1 (.double 9 10 16 2 11 5 11) (.split 4 4 (.double 10 9 11 2 11 17 15) (.double 9 10 11 2 11 17 15))) (.double 7 6 11 1 12 10 14)) (.double 6 7 8 1 12 17 15))) (by decide +kernel)

private theorem sector1placement0aaaabbb_excluded : Excluded (pack [266] [148] [161, 273] [76] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 3 (.split 5 0 (.split 5 3 (.double 5 13 14 17 14 17 13) (.split 4 0 (.double 7 6 14 1 12 10 12) (.double 6 7 14 1 12 8 12))) (.double 9 10 14 2 11 5 11)) (.double 5 9 14 17 14 17 9)) (by decide +kernel)

private theorem sector1placement0aaaabb_excluded : Excluded (pack [266] [148] [84, 98, 140, 161, 266, 273] [76] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector1placement0aaaabba_excluded sector1placement0aaaabbb_excluded

private theorem sector1placement0aaaab_excluded : Excluded (pack [98, 266] [148] [84, 98, 140, 161, 266, 273] [76] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 0 3 sector1placement0aaaaba_excluded sector1placement0aaaabb_excluded

private theorem sector1placement0aaaa_excluded : Excluded (pack [98, 140, 266] [148] [84, 98, 140, 161, 266, 273] [76] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 0 1 sector1placement0aaaaa_excluded sector1placement0aaaab_excluded

private theorem sector1placement0aaaba_excluded : Excluded (pack [84] [148] [84, 98, 140, 266] [76] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 2 4 (.split 2 1 (.split 4 1 (.split 5 0 (.split 5 1 (.double 10 9 16 2 11 5 11) (.split 4 4 (.double 10 9 11 2 11 17 15) (.double 9 10 11 2 11 17 15))) (.double 6 7 11 1 12 9 14)) (.double 7 6 8 1 12 17 15)) (.split 4 7 (.split 5 1 (.split 5 4 (.double 5 13 15 17 15 17 13) (.split 4 1 (.double 6 7 15 1 12 9 12) (.double 7 6 15 1 12 8 12))) (.double 10 9 15 2 11 5 11)) (.double 5 10 15 17 15 17 10))) (.split 4 0 (.split 5 1 (.split 5 0 (.double 10 9 16 2 11 5 11) (.split 4 3 (.double 10 9 11 2 11 17 14) (.double 9 10 11 2 11 17 14))) (.double 6 7 11 1 12 9 15)) (.double 7 6 8 1 12 17 14))) (by decide +kernel)

private theorem sector1placement0aaabb_excluded : Excluded (pack [84] [148] [161, 273] [76] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 6 (.split 5 0 (.split 5 3 (.double 5 13 14 17 14 17 13) (.split 4 0 (.double 6 7 14 1 12 9 12) (.double 7 6 14 1 12 8 12))) (.double 10 9 14 2 11 5 11)) (.double 5 10 14 17 14 17 10)) (by decide +kernel)

private theorem sector1placement0aaab_excluded : Excluded (pack [84] [148] [84, 98, 140, 161, 266, 273] [76] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector1placement0aaaba_excluded sector1placement0aaabb_excluded

private theorem sector1placement0aaa_excluded : Excluded (pack [84, 98, 140, 266] [148] [84, 98, 140, 161, 266, 273] [76] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 0 4 sector1placement0aaaa_excluded sector1placement0aaab_excluded

private theorem sector1placement0aab_excluded : Excluded (pack [161, 273] [148] [84, 98, 140, 161, 266, 273] [76] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 8 13 17 13 17 8) (by decide +kernel)

private theorem sector1placement0aa_excluded : Excluded (pack [84, 98, 140, 161, 266, 273] [148] [84, 98, 140, 161, 266, 273] [76] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 0 0 sector1placement0aaa_excluded sector1placement0aab_excluded

private theorem sector1placement0abaaaaaa_excluded : Excluded (pack [84] [148] [98, 140, 266] [97] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 2 1 (.split 4 1 (.split 5 1 (.split 5 0 (.double 10 8 16 2 11 5 11) (.split 5 4 (.split 4 0 (.double 7 6 16 1 12 8 12) (.double 8 10 11 2 11 17 14)) (.double 5 13 16 17 16 17 13))) (.double 7 6 11 1 12 8 15)) (.double 7 6 8 1 12 17 15)) (.split 4 7 (.split 5 1 (.split 5 4 (.double 5 13 15 17 15 17 13) (.split 4 1 (.double 6 7 15 1 12 9 12) (.double 7 6 15 1 12 8 12))) (.double 10 8 15 2 11 5 11)) (.double 5 10 15 17 15 17 10))) (by decide +kernel)

private theorem sector1placement0abaaaaab_excluded : Excluded (pack [84] [148] [84] [97] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 0 (.split 5 0 (.split 5 1 (.double 10 8 16 2 11 5 11) (.split 5 3 (.split 4 1 (.double 7 6 16 1 12 8 12) (.double 8 10 11 2 11 17 15)) (.double 5 13 16 17 16 17 13))) (.double 7 6 11 1 12 8 14)) (.double 7 6 8 1 12 17 14)) (by decide +kernel)

private theorem sector1placement0abaaaaa_excluded : Excluded (pack [84] [148] [84, 98, 140, 266] [97] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 4 sector1placement0abaaaaaa_excluded sector1placement0abaaaaab_excluded

private theorem sector1placement0abaaaab_excluded : Excluded (pack [84] [148] [161, 273] [97] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 6 (.split 5 0 (.split 5 3 (.double 5 13 14 17 14 17 13) (.split 4 0 (.double 6 7 14 1 12 9 12) (.double 7 6 14 1 12 8 12))) (.double 10 8 14 2 11 5 11)) (.double 5 10 14 17 14 17 10)) (by decide +kernel)

private theorem sector1placement0abaaaa_excluded : Excluded (pack [84] [148] [84, 98, 140, 161, 266, 273] [97] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector1placement0abaaaaa_excluded sector1placement0abaaaab_excluded

private theorem sector1placement0abaaabaaa_excluded : Excluded (pack [161] [148] [98, 140, 266] [97] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 2 1 (.split 4 2 (.split 5 0 (.split 5 1 (.double 8 10 16 2 11 5 11) (.split 5 3 (.split 4 0 (.double 8 10 11 2 11 17 15) (.double 8 10 13 2 11 5 14)) (.double 5 13 16 17 16 17 13))) (.double 6 7 11 1 12 10 14)) (.double 5 8 16 17 16 17 8)) (.split 4 1 (.split 5 1 (.split 5 4 (.double 5 13 15 17 15 17 13) (.split 4 4 (.double 6 7 15 1 12 10 12) (.double 7 6 15 1 12 9 12))) (.double 8 10 15 2 11 5 11)) (.double 5 8 15 17 15 17 8))) (by decide +kernel)

private theorem sector1placement0abaaabaab_excluded : Excluded (pack [161] [148] [84] [97] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 2 (.split 5 1 (.split 5 0 (.double 8 10 16 2 11 5 11) (.split 5 4 (.split 4 0 (.double 8 10 13 2 11 5 15) (.double 8 10 11 2 11 17 14)) (.double 5 13 16 17 16 17 13))) (.double 6 7 11 1 12 10 15)) (.double 5 8 16 17 16 17 8)) (by decide +kernel)

private theorem sector1placement0abaaabaa_excluded : Excluded (pack [161] [148] [84, 98, 140, 266] [97] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 4 sector1placement0abaaabaaa_excluded sector1placement0abaaabaab_excluded

private theorem sector1placement0abaaabab_excluded : Excluded (pack [161] [148] [161, 273] [97] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 0 (.split 5 0 (.split 5 3 (.double 5 13 14 17 14 17 13) (.split 4 3 (.double 6 7 14 1 12 10 12) (.double 7 6 14 1 12 9 12))) (.double 8 10 14 2 11 5 11)) (.double 5 8 14 17 14 17 8)) (by decide +kernel)

private theorem sector1placement0abaaaba_excluded : Excluded (pack [161] [148] [84, 98, 140, 161, 266, 273] [97] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector1placement0abaaabaa_excluded sector1placement0abaaabab_excluded

private theorem sector1placement0abaaabbaa_excluded : Excluded (pack [273] [148] [98, 140, 266] [97] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 2 1 (.split 4 2 (.split 5 1 (.split 5 0 (.double 8 10 16 2 11 5 11) (.split 5 4 (.split 4 0 (.double 8 10 13 2 11 5 15) (.double 8 10 11 2 11 17 14)) (.double 5 13 16 17 16 17 13))) (.double 7 6 11 1 12 10 15)) (.double 5 8 16 17 16 17 8)) (.split 4 1 (.split 5 1 (.split 5 4 (.double 5 13 15 17 15 17 13) (.split 4 4 (.double 7 6 15 1 12 10 12) (.double 6 7 15 1 12 9 12))) (.double 8 10 15 2 11 5 11)) (.double 5 8 15 17 15 17 8))) (by decide +kernel)

private theorem sector1placement0abaaabbab_excluded : Excluded (pack [273] [148] [84] [97] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 2 (.split 5 0 (.split 5 1 (.double 8 10 16 2 11 5 11) (.split 5 3 (.split 4 0 (.double 8 10 11 2 11 17 15) (.double 8 10 13 2 11 5 14)) (.double 5 13 16 17 16 17 13))) (.double 7 6 11 1 12 10 14)) (.double 5 8 16 17 16 17 8)) (by decide +kernel)

private theorem sector1placement0abaaabba_excluded : Excluded (pack [273] [148] [84, 98, 140, 266] [97] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 4 sector1placement0abaaabbaa_excluded sector1placement0abaaabbab_excluded

private theorem sector1placement0abaaabbb_excluded : Excluded (pack [273] [148] [161, 273] [97] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 0 (.split 5 0 (.split 5 3 (.double 5 13 14 17 14 17 13) (.split 4 3 (.double 7 6 14 1 12 10 12) (.double 6 7 14 1 12 9 12))) (.double 8 10 14 2 11 5 11)) (.double 5 8 14 17 14 17 8)) (by decide +kernel)

private theorem sector1placement0abaaabb_excluded : Excluded (pack [273] [148] [84, 98, 140, 161, 266, 273] [97] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector1placement0abaaabba_excluded sector1placement0abaaabbb_excluded

private theorem sector1placement0abaaab_excluded : Excluded (pack [161, 273] [148] [84, 98, 140, 161, 266, 273] [97] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 0 4 sector1placement0abaaaba_excluded sector1placement0abaaabb_excluded

private theorem sector1placement0abaaa_excluded : Excluded (pack [84, 161, 273] [148] [84, 98, 140, 161, 266, 273] [97] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 0 0 sector1placement0abaaaa_excluded sector1placement0abaaab_excluded

private theorem sector1placement0abaabaa_excluded : Excluded (pack [140] [148] [98, 140, 266] [97] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 2 1 (.split 4 0 (.split 5 0 (.split 5 1 (.double 10 8 16 2 11 5 11) (.split 5 3 (.split 4 1 (.double 6 7 16 1 12 8 12) (.double 8 10 11 2 11 17 15)) (.double 5 13 16 17 16 17 13))) (.double 6 7 11 1 12 8 14)) (.double 6 7 8 1 12 17 14)) (.split 4 7 (.split 5 1 (.split 5 4 (.double 5 13 15 17 15 17 13) (.split 4 1 (.double 7 6 15 1 12 9 12) (.double 6 7 15 1 12 8 12))) (.double 10 8 15 2 11 5 11)) (.double 5 10 15 17 15 17 10))) (by decide +kernel)

private theorem sector1placement0abaabab_excluded : Excluded (pack [140] [148] [84] [97] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 1 (.split 5 1 (.split 5 0 (.double 10 8 16 2 11 5 11) (.split 5 4 (.split 4 0 (.double 6 7 16 1 12 8 12) (.double 8 10 11 2 11 17 14)) (.double 5 13 16 17 16 17 13))) (.double 6 7 11 1 12 8 15)) (.double 6 7 8 1 12 17 15)) (by decide +kernel)

private theorem sector1placement0abaaba_excluded : Excluded (pack [140] [148] [84, 98, 140, 266] [97] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 4 sector1placement0abaabaa_excluded sector1placement0abaabab_excluded

private theorem sector1placement0abaabb_excluded : Excluded (pack [140] [148] [161, 273] [97] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 6 (.split 5 0 (.split 5 3 (.double 5 13 14 17 14 17 13) (.split 4 0 (.double 7 6 14 1 12 9 12) (.double 6 7 14 1 12 8 12))) (.double 10 8 14 2 11 5 11)) (.double 5 10 14 17 14 17 10)) (by decide +kernel)

private theorem sector1placement0abaab_excluded : Excluded (pack [140] [148] [84, 98, 140, 161, 266, 273] [97] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector1placement0abaaba_excluded sector1placement0abaabb_excluded

private theorem sector1placement0abaa_excluded : Excluded (pack [84, 140, 161, 273] [148] [84, 98, 140, 161, 266, 273] [97] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 0 3 sector1placement0abaaa_excluded sector1placement0abaab_excluded

private theorem sector1placement0abab_excluded : Excluded (pack [98, 266] [148] [84, 98, 140, 161, 266, 273] [97] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 9 13 17 13 17 9) (by decide +kernel)

private theorem sector1placement0aba_excluded : Excluded (pack [84, 98, 140, 161, 266, 273] [148] [84, 98, 140, 161, 266, 273] [97] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 0 1 sector1placement0abaa_excluded sector1placement0abab_excluded

private theorem sector1placement0abbaaaaa_excluded : Excluded (pack [98] [148] [98, 140, 266] [265] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 2 1 (.split 4 1 (.split 5 1 (.split 5 0 (.double 9 8 16 2 11 5 11) (.split 5 4 (.split 4 0 (.double 7 6 16 1 12 8 12) (.double 8 9 11 2 11 17 14)) (.double 5 13 16 17 16 17 13))) (.double 7 6 11 1 12 8 15)) (.double 7 6 8 1 12 17 15)) (.split 4 4 (.split 5 1 (.split 5 4 (.double 5 13 15 17 15 17 13) (.split 4 1 (.double 6 7 15 1 12 10 12) (.double 7 6 15 1 12 8 12))) (.double 9 8 15 2 11 5 11)) (.double 5 9 15 17 15 17 9))) (by decide +kernel)

private theorem sector1placement0abbaaaab_excluded : Excluded (pack [98] [148] [84] [265] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 0 (.split 5 0 (.split 5 1 (.double 9 8 16 2 11 5 11) (.split 5 3 (.split 4 1 (.double 7 6 16 1 12 8 12) (.double 8 9 11 2 11 17 15)) (.double 5 13 16 17 16 17 13))) (.double 7 6 11 1 12 8 14)) (.double 7 6 8 1 12 17 14)) (by decide +kernel)

private theorem sector1placement0abbaaaa_excluded : Excluded (pack [98] [148] [84, 98, 140, 266] [265] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 4 sector1placement0abbaaaaa_excluded sector1placement0abbaaaab_excluded

private theorem sector1placement0abbaaab_excluded : Excluded (pack [98] [148] [161, 273] [265] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 3 (.split 5 0 (.split 5 3 (.double 5 13 14 17 14 17 13) (.split 4 0 (.double 6 7 14 1 12 10 12) (.double 7 6 14 1 12 8 12))) (.double 9 8 14 2 11 5 11)) (.double 5 9 14 17 14 17 9)) (by decide +kernel)

private theorem sector1placement0abbaaa_excluded : Excluded (pack [98] [148] [84, 98, 140, 161, 266, 273] [265] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector1placement0abbaaaa_excluded sector1placement0abbaaab_excluded

private theorem sector1placement0abbaabaaa_excluded : Excluded (pack [161] [148] [98, 140, 266] [265] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 2 1 (.split 4 2 (.split 5 1 (.split 5 0 (.double 8 9 16 2 11 5 11) (.split 5 4 (.split 4 0 (.double 8 9 13 2 11 5 15) (.double 8 9 11 2 11 17 14)) (.double 5 13 16 17 16 17 13))) (.double 7 6 11 1 12 9 15)) (.double 5 8 16 17 16 17 8)) (.split 4 1 (.split 5 1 (.split 5 4 (.double 5 13 15 17 15 17 13) (.split 4 4 (.double 6 7 15 1 12 10 12) (.double 7 6 15 1 12 9 12))) (.double 8 9 15 2 11 5 11)) (.double 5 8 15 17 15 17 8))) (by decide +kernel)

private theorem sector1placement0abbaabaab_excluded : Excluded (pack [161] [148] [84] [265] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 2 (.split 5 0 (.split 5 1 (.double 8 9 16 2 11 5 11) (.split 5 3 (.split 4 0 (.double 8 9 11 2 11 17 15) (.double 8 9 13 2 11 5 14)) (.double 5 13 16 17 16 17 13))) (.double 7 6 11 1 12 9 14)) (.double 5 8 16 17 16 17 8)) (by decide +kernel)

private theorem sector1placement0abbaabaa_excluded : Excluded (pack [161] [148] [84, 98, 140, 266] [265] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 4 sector1placement0abbaabaaa_excluded sector1placement0abbaabaab_excluded

private theorem sector1placement0abbaabab_excluded : Excluded (pack [161] [148] [161, 273] [265] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 0 (.split 5 0 (.split 5 3 (.double 5 13 14 17 14 17 13) (.split 4 3 (.double 6 7 14 1 12 10 12) (.double 7 6 14 1 12 9 12))) (.double 8 9 14 2 11 5 11)) (.double 5 8 14 17 14 17 8)) (by decide +kernel)

private theorem sector1placement0abbaaba_excluded : Excluded (pack [161] [148] [84, 98, 140, 161, 266, 273] [265] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector1placement0abbaabaa_excluded sector1placement0abbaabab_excluded

private theorem sector1placement0abbaabbaa_excluded : Excluded (pack [273] [148] [98, 140, 266] [265] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 2 1 (.split 4 2 (.split 5 0 (.split 5 1 (.double 8 9 16 2 11 5 11) (.split 5 3 (.split 4 0 (.double 8 9 11 2 11 17 15) (.double 8 9 13 2 11 5 14)) (.double 5 13 16 17 16 17 13))) (.double 6 7 11 1 12 9 14)) (.double 5 8 16 17 16 17 8)) (.split 4 1 (.split 5 1 (.split 5 4 (.double 5 13 15 17 15 17 13) (.split 4 4 (.double 7 6 15 1 12 10 12) (.double 6 7 15 1 12 9 12))) (.double 8 9 15 2 11 5 11)) (.double 5 8 15 17 15 17 8))) (by decide +kernel)

private theorem sector1placement0abbaabbab_excluded : Excluded (pack [273] [148] [84] [265] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 2 (.split 5 1 (.split 5 0 (.double 8 9 16 2 11 5 11) (.split 5 4 (.split 4 0 (.double 8 9 13 2 11 5 15) (.double 8 9 11 2 11 17 14)) (.double 5 13 16 17 16 17 13))) (.double 6 7 11 1 12 9 15)) (.double 5 8 16 17 16 17 8)) (by decide +kernel)

private theorem sector1placement0abbaabba_excluded : Excluded (pack [273] [148] [84, 98, 140, 266] [265] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 4 sector1placement0abbaabbaa_excluded sector1placement0abbaabbab_excluded

private theorem sector1placement0abbaabbb_excluded : Excluded (pack [273] [148] [161, 273] [265] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 0 (.split 5 0 (.split 5 3 (.double 5 13 14 17 14 17 13) (.split 4 3 (.double 7 6 14 1 12 10 12) (.double 6 7 14 1 12 9 12))) (.double 8 9 14 2 11 5 11)) (.double 5 8 14 17 14 17 8)) (by decide +kernel)

private theorem sector1placement0abbaabb_excluded : Excluded (pack [273] [148] [84, 98, 140, 161, 266, 273] [265] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector1placement0abbaabba_excluded sector1placement0abbaabbb_excluded

private theorem sector1placement0abbaab_excluded : Excluded (pack [161, 273] [148] [84, 98, 140, 161, 266, 273] [265] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 0 4 sector1placement0abbaaba_excluded sector1placement0abbaabb_excluded

private theorem sector1placement0abbaa_excluded : Excluded (pack [98, 161, 273] [148] [84, 98, 140, 161, 266, 273] [265] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 0 0 sector1placement0abbaaa_excluded sector1placement0abbaab_excluded

private theorem sector1placement0abbabaa_excluded : Excluded (pack [266] [148] [98, 140, 266] [265] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 2 1 (.split 4 0 (.split 5 0 (.split 5 1 (.double 9 8 16 2 11 5 11) (.split 5 3 (.split 4 1 (.double 6 7 16 1 12 8 12) (.double 8 9 11 2 11 17 15)) (.double 5 13 16 17 16 17 13))) (.double 6 7 11 1 12 8 14)) (.double 6 7 8 1 12 17 14)) (.split 4 4 (.split 5 1 (.split 5 4 (.double 5 13 15 17 15 17 13) (.split 4 1 (.double 7 6 15 1 12 10 12) (.double 6 7 15 1 12 8 12))) (.double 9 8 15 2 11 5 11)) (.double 5 9 15 17 15 17 9))) (by decide +kernel)

private theorem sector1placement0abbabab_excluded : Excluded (pack [266] [148] [84] [265] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 1 (.split 5 1 (.split 5 0 (.double 9 8 16 2 11 5 11) (.split 5 4 (.split 4 0 (.double 6 7 16 1 12 8 12) (.double 8 9 11 2 11 17 14)) (.double 5 13 16 17 16 17 13))) (.double 6 7 11 1 12 8 15)) (.double 6 7 8 1 12 17 15)) (by decide +kernel)

private theorem sector1placement0abbaba_excluded : Excluded (pack [266] [148] [84, 98, 140, 266] [265] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 4 sector1placement0abbabaa_excluded sector1placement0abbabab_excluded

private theorem sector1placement0abbabb_excluded : Excluded (pack [266] [148] [161, 273] [265] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 3 (.split 5 0 (.split 5 3 (.double 5 13 14 17 14 17 13) (.split 4 0 (.double 7 6 14 1 12 10 12) (.double 6 7 14 1 12 8 12))) (.double 9 8 14 2 11 5 11)) (.double 5 9 14 17 14 17 9)) (by decide +kernel)

private theorem sector1placement0abbab_excluded : Excluded (pack [266] [148] [84, 98, 140, 161, 266, 273] [265] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector1placement0abbaba_excluded sector1placement0abbabb_excluded

private theorem sector1placement0abba_excluded : Excluded (pack [98, 161, 266, 273] [148] [84, 98, 140, 161, 266, 273] [265] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 0 3 sector1placement0abbaa_excluded sector1placement0abbab_excluded

private theorem sector1placement0abbb_excluded : Excluded (pack [84, 140] [148] [84, 98, 140, 161, 266, 273] [265] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 10 13 17 13 17 10) (by decide +kernel)

private theorem sector1placement0abb_excluded : Excluded (pack [84, 98, 140, 161, 266, 273] [148] [84, 98, 140, 161, 266, 273] [265] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 0 2 sector1placement0abba_excluded sector1placement0abbb_excluded

private theorem sector1placement0ab_excluded : Excluded (pack [84, 98, 140, 161, 266, 273] [148] [84, 98, 140, 161, 266, 273] [97, 265] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 3 sector1placement0aba_excluded sector1placement0abb_excluded

private theorem sector1placement0a_excluded : Excluded (pack [84, 98, 140, 161, 266, 273] [148] [84, 98, 140, 161, 266, 273] [76, 97, 265] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 0 sector1placement0aa_excluded sector1placement0ab_excluded

private theorem sector1placement0baaaaaa_excluded : Excluded (pack [84] [162] [84, 98, 140, 266] [76] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 2 4 (.split 2 1 (.split 4 1 (.split 5 0 (.split 5 1 (.double 5 7 11 1 12 10 16) (.split 4 4 (.double 10 9 11 2 11 17 15) (.double 9 10 11 2 11 17 15))) (.double 9 10 14 2 11 6 11)) (.double 7 5 8 1 12 17 15)) (.split 4 7 (.split 5 1 (.split 5 4 (.split 4 1 (.double 9 10 13 2 11 6 15) (.double 8 13 15 17 15 17 13)) (.double 5 7 12 1 12 17 15)) (.double 5 7 11 1 12 10 15)) (.double 5 7 10 1 12 17 15))) (.split 4 0 (.split 5 1 (.split 5 0 (.double 5 7 11 1 12 10 16) (.split 4 3 (.double 10 9 11 2 11 17 14) (.double 9 10 11 2 11 17 14))) (.double 9 10 15 2 11 6 11)) (.double 7 5 8 1 12 17 14))) (by decide +kernel)

private theorem sector1placement0baaaaab_excluded : Excluded (pack [84] [162] [161, 273] [76] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 6 (.split 5 0 (.split 5 3 (.split 4 0 (.double 9 10 13 2 11 6 14) (.double 8 13 14 17 14 17 13)) (.double 5 7 12 1 12 17 14)) (.double 5 7 11 1 12 10 14)) (.double 5 7 10 1 12 17 14)) (by decide +kernel)

private theorem sector1placement0baaaaa_excluded : Excluded (pack [84] [162] [84, 98, 140, 161, 266, 273] [76] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector1placement0baaaaaa_excluded sector1placement0baaaaab_excluded

private theorem sector1placement0baaaabaa_excluded : Excluded (pack [161] [162] [84, 98, 140, 266] [76] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 2 4 (.split 2 1 (.split 4 2 (.split 5 0 (.split 5 1 (.split 4 5 (.double 10 9 11 2 11 17 16) (.double 9 10 11 2 11 17 16)) (.double 7 5 11 1 12 9 15)) (.double 10 9 14 2 11 6 11)) (.double 5 7 8 1 12 17 16)) (.split 4 1 (.split 5 4 (.split 5 1 (.double 5 7 13 1 12 8 15) (.split 4 4 (.double 10 9 11 2 11 17 15) (.double 9 10 11 2 11 17 15))) (.double 5 7 12 1 12 17 15)) (.double 5 7 8 1 12 17 15))) (.split 4 2 (.split 5 0 (.split 5 1 (.split 4 5 (.double 10 9 11 2 11 17 16) (.double 9 10 11 2 11 17 16)) (.double 10 9 15 2 11 6 11)) (.double 7 5 11 1 12 9 14)) (.double 5 7 8 1 12 17 16))) (by decide +kernel)

private theorem sector1placement0baaaabab_excluded : Excluded (pack [161] [162] [161, 273] [76] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 0 (.split 5 3 (.split 5 0 (.double 5 7 13 1 12 8 14) (.split 4 3 (.double 10 9 11 2 11 17 14) (.double 9 10 11 2 11 17 14))) (.double 5 7 12 1 12 17 14)) (.double 5 7 8 1 12 17 14)) (by decide +kernel)

private theorem sector1placement0baaaaba_excluded : Excluded (pack [161] [162] [84, 98, 140, 161, 266, 273] [76] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector1placement0baaaabaa_excluded sector1placement0baaaabab_excluded

private theorem sector1placement0baaaabba_excluded : Excluded (pack [273] [162] [84, 98, 140, 266] [76] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 2 4 (.split 2 1 (.split 4 2 (.split 5 0 (.split 5 1 (.split 4 5 (.double 10 9 11 2 11 17 16) (.double 9 10 11 2 11 17 16)) (.double 7 5 11 1 12 10 15)) (.double 9 10 14 2 11 6 11)) (.double 5 7 8 1 12 17 16)) (.split 4 1 (.split 5 4 (.split 5 1 (.double 5 7 13 1 12 8 15) (.split 4 4 (.double 10 9 11 2 11 17 15) (.double 9 10 11 2 11 17 15))) (.double 5 7 12 1 12 17 15)) (.double 5 7 8 1 12 17 15))) (.split 4 2 (.split 5 0 (.split 5 1 (.split 4 5 (.double 10 9 11 2 11 17 16) (.double 9 10 11 2 11 17 16)) (.double 9 10 15 2 11 6 11)) (.double 7 5 11 1 12 10 14)) (.double 5 7 8 1 12 17 16))) (by decide +kernel)

private theorem sector1placement0baaaabbb_excluded : Excluded (pack [273] [162] [161, 273] [76] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 0 (.split 5 3 (.split 5 0 (.double 5 7 13 1 12 8 14) (.split 4 3 (.double 10 9 11 2 11 17 14) (.double 9 10 11 2 11 17 14))) (.double 5 7 12 1 12 17 14)) (.double 5 7 8 1 12 17 14)) (by decide +kernel)

private theorem sector1placement0baaaabb_excluded : Excluded (pack [273] [162] [84, 98, 140, 161, 266, 273] [76] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector1placement0baaaabba_excluded sector1placement0baaaabbb_excluded

private theorem sector1placement0baaaab_excluded : Excluded (pack [161, 273] [162] [84, 98, 140, 161, 266, 273] [76] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 0 4 sector1placement0baaaaba_excluded sector1placement0baaaabb_excluded

private theorem sector1placement0baaaa_excluded : Excluded (pack [84, 161, 273] [162] [84, 98, 140, 161, 266, 273] [76] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 0 0 sector1placement0baaaaa_excluded sector1placement0baaaab_excluded

private theorem sector1placement0baaaba_excluded : Excluded (pack [98] [162] [84, 98, 140, 266] [76] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 2 4 (.split 2 1 (.split 4 1 (.split 5 0 (.split 5 1 (.double 5 7 11 1 12 9 16) (.split 4 4 (.double 10 9 11 2 11 17 15) (.double 9 10 11 2 11 17 15))) (.double 10 9 14 2 11 6 11)) (.double 7 5 8 1 12 17 15)) (.split 4 4 (.split 5 1 (.split 5 4 (.split 4 1 (.double 10 9 13 2 11 6 15) (.double 8 13 15 17 15 17 13)) (.double 5 7 12 1 12 17 15)) (.double 5 7 11 1 12 9 15)) (.double 5 7 9 1 12 17 15))) (.split 4 0 (.split 5 1 (.split 5 0 (.double 5 7 11 1 12 9 16) (.split 4 3 (.double 10 9 11 2 11 17 14) (.double 9 10 11 2 11 17 14))) (.double 10 9 15 2 11 6 11)) (.double 7 5 8 1 12 17 14))) (by decide +kernel)

private theorem sector1placement0baaabb_excluded : Excluded (pack [98] [162] [161, 273] [76] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 3 (.split 5 0 (.split 5 3 (.split 4 0 (.double 10 9 13 2 11 6 14) (.double 8 13 14 17 14 17 13)) (.double 5 7 12 1 12 17 14)) (.double 5 7 11 1 12 9 14)) (.double 5 7 9 1 12 17 14)) (by decide +kernel)

private theorem sector1placement0baaab_excluded : Excluded (pack [98] [162] [84, 98, 140, 161, 266, 273] [76] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector1placement0baaaba_excluded sector1placement0baaabb_excluded

private theorem sector1placement0baaa_excluded : Excluded (pack [84, 98, 161, 273] [162] [84, 98, 140, 161, 266, 273] [76] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 0 1 sector1placement0baaaa_excluded sector1placement0baaab_excluded

private theorem sector1placement0baab_excluded : Excluded (pack [140, 266] [162] [84, 98, 140, 161, 266, 273] [76] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 6 8 13 17 13 17 8) (by decide +kernel)

private theorem sector1placement0baa_excluded : Excluded (pack [84, 98, 140, 161, 266, 273] [162] [84, 98, 140, 161, 266, 273] [76] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 0 3 sector1placement0baaa_excluded sector1placement0baab_excluded

private theorem sector1placement0babaaaaaa_excluded : Excluded (pack [140] [162] [98, 140, 266] [97] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 2 1 (.split 4 0 (.split 5 0 (.split 5 1 (.double 5 7 11 1 12 10 16) (.split 5 3 (.double 5 7 12 1 12 17 16) (.split 4 1 (.double 8 10 13 2 11 6 16) (.double 8 10 11 2 11 17 15)))) (.double 8 10 14 2 11 6 11)) (.double 6 8 14 17 14 17 8)) (.split 4 7 (.split 5 1 (.split 5 4 (.split 4 1 (.double 9 13 15 17 15 17 13) (.double 8 10 13 2 11 6 15)) (.double 5 7 12 1 12 17 15)) (.double 5 7 11 1 12 10 15)) (.double 5 7 10 1 12 17 15))) (by decide +kernel)

private theorem sector1placement0babaaaaab_excluded : Excluded (pack [140] [162] [84] [97] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 1 (.split 5 1 (.split 5 0 (.double 5 7 11 1 12 10 16) (.split 5 4 (.double 5 7 12 1 12 17 16) (.split 4 0 (.double 8 10 13 2 11 6 16) (.double 8 10 11 2 11 17 14)))) (.double 8 10 15 2 11 6 11)) (.double 6 8 15 17 15 17 8)) (by decide +kernel)

private theorem sector1placement0babaaaaa_excluded : Excluded (pack [140] [162] [84, 98, 140, 266] [97] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 4 sector1placement0babaaaaaa_excluded sector1placement0babaaaaab_excluded

private theorem sector1placement0babaaaab_excluded : Excluded (pack [140] [162] [161, 273] [97] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 6 (.split 5 0 (.split 5 3 (.split 4 0 (.double 9 13 14 17 14 17 13) (.double 8 10 13 2 11 6 14)) (.double 5 7 12 1 12 17 14)) (.double 5 7 11 1 12 10 14)) (.double 5 7 10 1 12 17 14)) (by decide +kernel)

private theorem sector1placement0babaaaa_excluded : Excluded (pack [140] [162] [84, 98, 140, 161, 266, 273] [97] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector1placement0babaaaaa_excluded sector1placement0babaaaab_excluded

private theorem sector1placement0babaaabaaa_excluded : Excluded (pack [98] [162] [98, 140, 266] [97] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 2 1 (.split 4 1 (.split 5 0 (.split 5 1 (.split 5 3 (.double 6 13 14 17 14 17 13) (.split 4 0 (.double 8 10 11 2 11 17 16) (.double 7 5 14 1 12 8 12))) (.double 7 5 11 1 12 8 15)) (.double 10 8 14 2 11 6 11)) (.double 7 5 8 1 12 17 15)) (.split 4 4 (.split 5 4 (.split 5 1 (.double 5 7 13 1 12 9 15) (.split 4 1 (.double 10 8 11 2 11 17 15) (.double 8 10 11 2 11 17 15))) (.double 5 7 12 1 12 17 15)) (.double 5 7 9 1 12 17 15))) (by decide +kernel)

private theorem sector1placement0babaaabaab_excluded : Excluded (pack [98] [162] [84] [97] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 0 (.split 5 0 (.split 5 1 (.split 5 3 (.split 4 1 (.double 8 10 11 2 11 17 16) (.double 7 5 15 1 12 8 12)) (.double 6 13 15 17 15 17 13)) (.double 10 8 15 2 11 6 11)) (.double 7 5 11 1 12 8 14)) (.double 7 5 8 1 12 17 14)) (by decide +kernel)

private theorem sector1placement0babaaabaa_excluded : Excluded (pack [98] [162] [84, 98, 140, 266] [97] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 4 sector1placement0babaaabaaa_excluded sector1placement0babaaabaab_excluded

private theorem sector1placement0babaaabab_excluded : Excluded (pack [98] [162] [161, 273] [97] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 3 (.split 5 3 (.split 5 0 (.double 5 7 13 1 12 9 14) (.split 4 0 (.double 10 8 11 2 11 17 14) (.double 8 10 11 2 11 17 14))) (.double 5 7 12 1 12 17 14)) (.double 5 7 9 1 12 17 14)) (by decide +kernel)

private theorem sector1placement0babaaaba_excluded : Excluded (pack [98] [162] [84, 98, 140, 161, 266, 273] [97] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector1placement0babaaabaa_excluded sector1placement0babaaabab_excluded

private theorem sector1placement0babaaabbaa_excluded : Excluded (pack [266] [162] [98, 140, 266] [97] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 2 1 (.split 4 0 (.split 5 0 (.split 5 1 (.split 5 3 (.double 6 13 14 17 14 17 13) (.split 4 1 (.double 8 10 11 2 11 17 16) (.double 8 10 13 2 11 6 15))) (.double 7 5 11 1 12 10 15)) (.double 8 10 14 2 11 6 11)) (.double 6 8 14 17 14 17 8)) (.split 4 4 (.split 5 4 (.split 5 1 (.double 5 7 13 1 12 9 15) (.split 4 1 (.double 10 8 11 2 11 17 15) (.double 8 10 11 2 11 17 15))) (.double 5 7 12 1 12 17 15)) (.double 5 7 9 1 12 17 15))) (by decide +kernel)

private theorem sector1placement0babaaabbab_excluded : Excluded (pack [266] [162] [84] [97] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 1 (.split 5 0 (.split 5 1 (.split 5 3 (.split 4 0 (.double 8 10 11 2 11 17 16) (.double 8 10 13 2 11 6 14)) (.double 6 13 15 17 15 17 13)) (.double 8 10 15 2 11 6 11)) (.double 7 5 11 1 12 10 14)) (.double 6 8 15 17 15 17 8)) (by decide +kernel)

private theorem sector1placement0babaaabba_excluded : Excluded (pack [266] [162] [84, 98, 140, 266] [97] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 4 sector1placement0babaaabbaa_excluded sector1placement0babaaabbab_excluded

private theorem sector1placement0babaaabbb_excluded : Excluded (pack [266] [162] [161, 273] [97] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 3 (.split 5 3 (.split 5 0 (.double 5 7 13 1 12 9 14) (.split 4 0 (.double 10 8 11 2 11 17 14) (.double 8 10 11 2 11 17 14))) (.double 5 7 12 1 12 17 14)) (.double 5 7 9 1 12 17 14)) (by decide +kernel)

private theorem sector1placement0babaaabb_excluded : Excluded (pack [266] [162] [84, 98, 140, 161, 266, 273] [97] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector1placement0babaaabba_excluded sector1placement0babaaabbb_excluded

private theorem sector1placement0babaaab_excluded : Excluded (pack [98, 266] [162] [84, 98, 140, 161, 266, 273] [97] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 0 3 sector1placement0babaaaba_excluded sector1placement0babaaabb_excluded

private theorem sector1placement0babaaa_excluded : Excluded (pack [98, 140, 266] [162] [84, 98, 140, 161, 266, 273] [97] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 0 1 sector1placement0babaaaa_excluded sector1placement0babaaab_excluded

private theorem sector1placement0babaabaa_excluded : Excluded (pack [161] [162] [98, 140, 266] [97] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 2 1 (.split 4 2 (.split 5 0 (.split 5 1 (.double 5 7 11 1 12 8 16) (.split 5 3 (.double 5 7 12 1 12 17 16) (.split 4 0 (.double 8 10 11 2 11 17 15) (.double 5 7 14 1 12 8 12)))) (.double 10 8 14 2 11 6 11)) (.double 5 7 8 1 12 17 16)) (.split 4 1 (.split 5 1 (.split 5 4 (.split 4 4 (.double 10 8 13 2 11 6 15) (.double 9 13 15 17 15 17 13)) (.double 5 7 12 1 12 17 15)) (.double 5 7 11 1 12 8 15)) (.double 5 7 8 1 12 17 15))) (by decide +kernel)

private theorem sector1placement0babaabab_excluded : Excluded (pack [161] [162] [84] [97] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 2 (.split 5 1 (.split 5 0 (.double 5 7 11 1 12 8 16) (.split 5 4 (.double 5 7 12 1 12 17 16) (.split 4 0 (.double 5 7 15 1 12 8 12) (.double 8 10 11 2 11 17 14)))) (.double 10 8 15 2 11 6 11)) (.double 5 7 8 1 12 17 16)) (by decide +kernel)

private theorem sector1placement0babaaba_excluded : Excluded (pack [161] [162] [84, 98, 140, 266] [97] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 4 sector1placement0babaabaa_excluded sector1placement0babaabab_excluded

private theorem sector1placement0babaabb_excluded : Excluded (pack [161] [162] [161, 273] [97] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 0 (.split 5 0 (.split 5 3 (.split 4 3 (.double 10 8 13 2 11 6 14) (.double 9 13 14 17 14 17 13)) (.double 5 7 12 1 12 17 14)) (.double 5 7 11 1 12 8 14)) (.double 5 7 8 1 12 17 14)) (by decide +kernel)

private theorem sector1placement0babaab_excluded : Excluded (pack [161] [162] [84, 98, 140, 161, 266, 273] [97] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector1placement0babaaba_excluded sector1placement0babaabb_excluded

private theorem sector1placement0babaa_excluded : Excluded (pack [98, 140, 161, 266] [162] [84, 98, 140, 161, 266, 273] [97] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 0 0 sector1placement0babaaa_excluded sector1placement0babaab_excluded

private theorem sector1placement0babab_excluded : Excluded (pack [84, 273] [162] [84, 98, 140, 161, 266, 273] [97] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 6 9 13 17 13 17 9) (by decide +kernel)

private theorem sector1placement0baba_excluded : Excluded (pack [84, 98, 140, 161, 266, 273] [162] [84, 98, 140, 161, 266, 273] [97] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 0 4 sector1placement0babaa_excluded sector1placement0babab_excluded

private theorem sector1placement0babbaaaaaa_excluded : Excluded (pack [84] [162] [98, 140, 266] [265] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 2 1 (.split 4 1 (.split 5 0 (.split 5 1 (.split 5 3 (.double 6 13 14 17 14 17 13) (.split 4 0 (.double 8 9 11 2 11 17 16) (.double 7 5 14 1 12 8 12))) (.double 7 5 11 1 12 8 15)) (.double 9 8 14 2 11 6 11)) (.double 7 5 8 1 12 17 15)) (.split 4 7 (.split 5 4 (.split 5 1 (.double 5 7 13 1 12 10 15) (.split 4 1 (.double 9 8 11 2 11 17 15) (.double 8 9 11 2 11 17 15))) (.double 5 7 12 1 12 17 15)) (.double 5 7 10 1 12 17 15))) (by decide +kernel)

private theorem sector1placement0babbaaaaab_excluded : Excluded (pack [84] [162] [84] [265] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 0 (.split 5 0 (.split 5 1 (.split 5 3 (.split 4 1 (.double 8 9 11 2 11 17 16) (.double 7 5 15 1 12 8 12)) (.double 6 13 15 17 15 17 13)) (.double 9 8 15 2 11 6 11)) (.double 7 5 11 1 12 8 14)) (.double 7 5 8 1 12 17 14)) (by decide +kernel)

private theorem sector1placement0babbaaaaa_excluded : Excluded (pack [84] [162] [84, 98, 140, 266] [265] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 4 sector1placement0babbaaaaaa_excluded sector1placement0babbaaaaab_excluded

private theorem sector1placement0babbaaaab_excluded : Excluded (pack [84] [162] [161, 273] [265] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 6 (.split 5 3 (.split 5 0 (.double 5 7 13 1 12 10 14) (.split 4 0 (.double 9 8 11 2 11 17 14) (.double 8 9 11 2 11 17 14))) (.double 5 7 12 1 12 17 14)) (.double 5 7 10 1 12 17 14)) (by decide +kernel)

private theorem sector1placement0babbaaaa_excluded : Excluded (pack [84] [162] [84, 98, 140, 161, 266, 273] [265] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector1placement0babbaaaaa_excluded sector1placement0babbaaaab_excluded

private theorem sector1placement0babbaaabaa_excluded : Excluded (pack [140] [162] [98, 140, 266] [265] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 2 1 (.split 4 0 (.split 5 0 (.split 5 1 (.split 5 3 (.double 6 13 14 17 14 17 13) (.split 4 1 (.double 8 9 11 2 11 17 16) (.double 8 9 13 2 11 6 15))) (.double 7 5 11 1 12 9 15)) (.double 8 9 14 2 11 6 11)) (.double 6 8 14 17 14 17 8)) (.split 4 7 (.split 5 4 (.split 5 1 (.double 5 7 13 1 12 10 15) (.split 4 1 (.double 9 8 11 2 11 17 15) (.double 8 9 11 2 11 17 15))) (.double 5 7 12 1 12 17 15)) (.double 5 7 10 1 12 17 15))) (by decide +kernel)

private theorem sector1placement0babbaaabab_excluded : Excluded (pack [140] [162] [84] [265] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 1 (.split 5 0 (.split 5 1 (.split 5 3 (.split 4 0 (.double 8 9 11 2 11 17 16) (.double 8 9 13 2 11 6 14)) (.double 6 13 15 17 15 17 13)) (.double 8 9 15 2 11 6 11)) (.double 7 5 11 1 12 9 14)) (.double 6 8 15 17 15 17 8)) (by decide +kernel)

private theorem sector1placement0babbaaaba_excluded : Excluded (pack [140] [162] [84, 98, 140, 266] [265] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 4 sector1placement0babbaaabaa_excluded sector1placement0babbaaabab_excluded

private theorem sector1placement0babbaaabb_excluded : Excluded (pack [140] [162] [161, 273] [265] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 6 (.split 5 3 (.split 5 0 (.double 5 7 13 1 12 10 14) (.split 4 0 (.double 9 8 11 2 11 17 14) (.double 8 9 11 2 11 17 14))) (.double 5 7 12 1 12 17 14)) (.double 5 7 10 1 12 17 14)) (by decide +kernel)

private theorem sector1placement0babbaaab_excluded : Excluded (pack [140] [162] [84, 98, 140, 161, 266, 273] [265] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector1placement0babbaaaba_excluded sector1placement0babbaaabb_excluded

private theorem sector1placement0babbaaa_excluded : Excluded (pack [84, 140] [162] [84, 98, 140, 161, 266, 273] [265] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 0 3 sector1placement0babbaaaa_excluded sector1placement0babbaaab_excluded

private theorem sector1placement0babbaabaa_excluded : Excluded (pack [266] [162] [98, 140, 266] [265] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 2 1 (.split 4 0 (.split 5 0 (.split 5 1 (.double 5 7 11 1 12 9 16) (.split 5 3 (.double 5 7 12 1 12 17 16) (.split 4 1 (.double 8 9 13 2 11 6 16) (.double 8 9 11 2 11 17 15)))) (.double 8 9 14 2 11 6 11)) (.double 6 8 14 17 14 17 8)) (.split 4 4 (.split 5 1 (.split 5 4 (.split 4 1 (.double 10 13 15 17 15 17 13) (.double 8 9 13 2 11 6 15)) (.double 5 7 12 1 12 17 15)) (.double 5 7 11 1 12 9 15)) (.double 5 7 9 1 12 17 15))) (by decide +kernel)

private theorem sector1placement0babbaabab_excluded : Excluded (pack [266] [162] [84] [265] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 1 (.split 5 1 (.split 5 0 (.double 5 7 11 1 12 9 16) (.split 5 4 (.double 5 7 12 1 12 17 16) (.split 4 0 (.double 8 9 13 2 11 6 16) (.double 8 9 11 2 11 17 14)))) (.double 8 9 15 2 11 6 11)) (.double 6 8 15 17 15 17 8)) (by decide +kernel)

private theorem sector1placement0babbaaba_excluded : Excluded (pack [266] [162] [84, 98, 140, 266] [265] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 4 sector1placement0babbaabaa_excluded sector1placement0babbaabab_excluded

private theorem sector1placement0babbaabb_excluded : Excluded (pack [266] [162] [161, 273] [265] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 3 (.split 5 0 (.split 5 3 (.split 4 0 (.double 10 13 14 17 14 17 13) (.double 8 9 13 2 11 6 14)) (.double 5 7 12 1 12 17 14)) (.double 5 7 11 1 12 9 14)) (.double 5 7 9 1 12 17 14)) (by decide +kernel)

private theorem sector1placement0babbaab_excluded : Excluded (pack [266] [162] [84, 98, 140, 161, 266, 273] [265] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector1placement0babbaaba_excluded sector1placement0babbaabb_excluded

private theorem sector1placement0babbaa_excluded : Excluded (pack [84, 140, 266] [162] [84, 98, 140, 161, 266, 273] [265] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 0 1 sector1placement0babbaaa_excluded sector1placement0babbaab_excluded

private theorem sector1placement0babbabaa_excluded : Excluded (pack [273] [162] [98, 140, 266] [265] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 2 1 (.split 4 2 (.split 5 0 (.split 5 1 (.double 5 7 11 1 12 8 16) (.split 5 3 (.double 5 7 12 1 12 17 16) (.split 4 0 (.double 8 9 11 2 11 17 15) (.double 5 7 14 1 12 8 12)))) (.double 9 8 14 2 11 6 11)) (.double 5 7 8 1 12 17 16)) (.split 4 1 (.split 5 1 (.split 5 4 (.split 4 4 (.double 10 13 15 17 15 17 13) (.double 9 8 13 2 11 6 15)) (.double 5 7 12 1 12 17 15)) (.double 5 7 11 1 12 8 15)) (.double 5 7 8 1 12 17 15))) (by decide +kernel)

private theorem sector1placement0babbabab_excluded : Excluded (pack [273] [162] [84] [265] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 2 (.split 5 1 (.split 5 0 (.double 5 7 11 1 12 8 16) (.split 5 4 (.double 5 7 12 1 12 17 16) (.split 4 0 (.double 5 7 15 1 12 8 12) (.double 8 9 11 2 11 17 14)))) (.double 9 8 15 2 11 6 11)) (.double 5 7 8 1 12 17 16)) (by decide +kernel)

private theorem sector1placement0babbaba_excluded : Excluded (pack [273] [162] [84, 98, 140, 266] [265] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 4 sector1placement0babbabaa_excluded sector1placement0babbabab_excluded

private theorem sector1placement0babbabb_excluded : Excluded (pack [273] [162] [161, 273] [265] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 0 (.split 5 0 (.split 5 3 (.split 4 3 (.double 10 13 14 17 14 17 13) (.double 9 8 13 2 11 6 14)) (.double 5 7 12 1 12 17 14)) (.double 5 7 11 1 12 8 14)) (.double 5 7 8 1 12 17 14)) (by decide +kernel)

private theorem sector1placement0babbab_excluded : Excluded (pack [273] [162] [84, 98, 140, 161, 266, 273] [265] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector1placement0babbaba_excluded sector1placement0babbabb_excluded

private theorem sector1placement0babba_excluded : Excluded (pack [84, 140, 266, 273] [162] [84, 98, 140, 161, 266, 273] [265] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 0 0 sector1placement0babbaa_excluded sector1placement0babbab_excluded

private theorem sector1placement0babbb_excluded : Excluded (pack [98, 161] [162] [84, 98, 140, 161, 266, 273] [265] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 6 10 13 17 13 17 10) (by decide +kernel)

private theorem sector1placement0babb_excluded : Excluded (pack [84, 98, 140, 161, 266, 273] [162] [84, 98, 140, 161, 266, 273] [265] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 0 5 sector1placement0babba_excluded sector1placement0babbb_excluded

private theorem sector1placement0bab_excluded : Excluded (pack [84, 98, 140, 161, 266, 273] [162] [84, 98, 140, 161, 266, 273] [97, 265] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 3 sector1placement0baba_excluded sector1placement0babb_excluded

private theorem sector1placement0ba_excluded : Excluded (pack [84, 98, 140, 161, 266, 273] [162] [84, 98, 140, 161, 266, 273] [76, 97, 265] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 0 sector1placement0baa_excluded sector1placement0bab_excluded

private theorem sector1placement0bbaaaaa_excluded : Excluded (pack [140] [274] [84, 98, 140, 266] [76] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 2 4 (.split 2 1 (.split 4 0 (.split 5 1 (.split 5 0 (.double 5 6 11 1 12 10 16) (.split 4 3 (.double 10 9 11 2 11 17 14) (.double 9 10 11 2 11 17 14))) (.double 9 10 15 2 11 7 11)) (.double 6 5 8 1 12 17 14)) (.split 4 7 (.split 5 1 (.split 5 4 (.split 4 1 (.double 9 10 13 2 11 7 15) (.double 8 13 15 17 15 17 13)) (.double 5 6 12 1 12 17 15)) (.double 5 6 11 1 12 10 15)) (.double 5 6 10 1 12 17 15))) (.split 4 1 (.split 5 0 (.split 5 1 (.double 5 6 11 1 12 10 16) (.split 4 4 (.double 10 9 11 2 11 17 15) (.double 9 10 11 2 11 17 15))) (.double 9 10 14 2 11 7 11)) (.double 6 5 8 1 12 17 15))) (by decide +kernel)

private theorem sector1placement0bbaaaab_excluded : Excluded (pack [140] [274] [161, 273] [76] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 6 (.split 5 0 (.split 5 3 (.split 4 0 (.double 9 10 13 2 11 7 14) (.double 8 13 14 17 14 17 13)) (.double 5 6 12 1 12 17 14)) (.double 5 6 11 1 12 10 14)) (.double 5 6 10 1 12 17 14)) (by decide +kernel)

private theorem sector1placement0bbaaaa_excluded : Excluded (pack [140] [274] [84, 98, 140, 161, 266, 273] [76] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector1placement0bbaaaaa_excluded sector1placement0bbaaaab_excluded

private theorem sector1placement0bbaaabaa_excluded : Excluded (pack [161] [274] [84, 98, 140, 266] [76] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 2 4 (.split 2 1 (.split 4 2 (.split 5 0 (.split 5 1 (.split 4 5 (.double 10 9 11 2 11 17 16) (.double 9 10 11 2 11 17 16)) (.double 9 10 15 2 11 7 11)) (.double 6 5 11 1 12 10 14)) (.double 5 6 8 1 12 17 16)) (.split 4 1 (.split 5 4 (.split 5 1 (.double 5 6 13 1 12 8 15) (.split 4 4 (.double 10 9 11 2 11 17 15) (.double 9 10 11 2 11 17 15))) (.double 5 6 12 1 12 17 15)) (.double 5 6 8 1 12 17 15))) (.split 4 2 (.split 5 0 (.split 5 1 (.split 4 5 (.double 10 9 11 2 11 17 16) (.double 9 10 11 2 11 17 16)) (.double 6 5 11 1 12 10 15)) (.double 9 10 14 2 11 7 11)) (.double 5 6 8 1 12 17 16))) (by decide +kernel)

private theorem sector1placement0bbaaabab_excluded : Excluded (pack [161] [274] [161, 273] [76] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 0 (.split 5 3 (.split 5 0 (.double 5 6 13 1 12 8 14) (.split 4 3 (.double 10 9 11 2 11 17 14) (.double 9 10 11 2 11 17 14))) (.double 5 6 12 1 12 17 14)) (.double 5 6 8 1 12 17 14)) (by decide +kernel)

private theorem sector1placement0bbaaaba_excluded : Excluded (pack [161] [274] [84, 98, 140, 161, 266, 273] [76] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector1placement0bbaaabaa_excluded sector1placement0bbaaabab_excluded

private theorem sector1placement0bbaaabba_excluded : Excluded (pack [273] [274] [84, 98, 140, 266] [76] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 2 4 (.split 2 1 (.split 4 2 (.split 5 0 (.split 5 1 (.split 4 5 (.double 10 9 11 2 11 17 16) (.double 9 10 11 2 11 17 16)) (.double 10 9 15 2 11 7 11)) (.double 6 5 11 1 12 9 14)) (.double 5 6 8 1 12 17 16)) (.split 4 1 (.split 5 4 (.split 5 1 (.double 5 6 13 1 12 8 15) (.split 4 4 (.double 10 9 11 2 11 17 15) (.double 9 10 11 2 11 17 15))) (.double 5 6 12 1 12 17 15)) (.double 5 6 8 1 12 17 15))) (.split 4 2 (.split 5 0 (.split 5 1 (.split 4 5 (.double 10 9 11 2 11 17 16) (.double 9 10 11 2 11 17 16)) (.double 6 5 11 1 12 9 15)) (.double 10 9 14 2 11 7 11)) (.double 5 6 8 1 12 17 16))) (by decide +kernel)

private theorem sector1placement0bbaaabbb_excluded : Excluded (pack [273] [274] [161, 273] [76] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 0 (.split 5 3 (.split 5 0 (.double 5 6 13 1 12 8 14) (.split 4 3 (.double 10 9 11 2 11 17 14) (.double 9 10 11 2 11 17 14))) (.double 5 6 12 1 12 17 14)) (.double 5 6 8 1 12 17 14)) (by decide +kernel)

private theorem sector1placement0bbaaabb_excluded : Excluded (pack [273] [274] [84, 98, 140, 161, 266, 273] [76] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector1placement0bbaaabba_excluded sector1placement0bbaaabbb_excluded

private theorem sector1placement0bbaaab_excluded : Excluded (pack [161, 273] [274] [84, 98, 140, 161, 266, 273] [76] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 0 4 sector1placement0bbaaaba_excluded sector1placement0bbaaabb_excluded

private theorem sector1placement0bbaaa_excluded : Excluded (pack [140, 161, 273] [274] [84, 98, 140, 161, 266, 273] [76] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 0 0 sector1placement0bbaaaa_excluded sector1placement0bbaaab_excluded

private theorem sector1placement0bbaaba_excluded : Excluded (pack [266] [274] [84, 98, 140, 266] [76] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 2 4 (.split 2 1 (.split 4 0 (.split 5 1 (.split 5 0 (.double 5 6 11 1 12 9 16) (.split 4 3 (.double 10 9 11 2 11 17 14) (.double 9 10 11 2 11 17 14))) (.double 10 9 15 2 11 7 11)) (.double 6 5 8 1 12 17 14)) (.split 4 4 (.split 5 1 (.split 5 4 (.split 4 1 (.double 10 9 13 2 11 7 15) (.double 8 13 15 17 15 17 13)) (.double 5 6 12 1 12 17 15)) (.double 5 6 11 1 12 9 15)) (.double 5 6 9 1 12 17 15))) (.split 4 1 (.split 5 0 (.split 5 1 (.double 5 6 11 1 12 9 16) (.split 4 4 (.double 10 9 11 2 11 17 15) (.double 9 10 11 2 11 17 15))) (.double 10 9 14 2 11 7 11)) (.double 6 5 8 1 12 17 15))) (by decide +kernel)

private theorem sector1placement0bbaabb_excluded : Excluded (pack [266] [274] [161, 273] [76] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 3 (.split 5 0 (.split 5 3 (.split 4 0 (.double 10 9 13 2 11 7 14) (.double 8 13 14 17 14 17 13)) (.double 5 6 12 1 12 17 14)) (.double 5 6 11 1 12 9 14)) (.double 5 6 9 1 12 17 14)) (by decide +kernel)

private theorem sector1placement0bbaab_excluded : Excluded (pack [266] [274] [84, 98, 140, 161, 266, 273] [76] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector1placement0bbaaba_excluded sector1placement0bbaabb_excluded

private theorem sector1placement0bbaa_excluded : Excluded (pack [140, 161, 266, 273] [274] [84, 98, 140, 161, 266, 273] [76] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 0 1 sector1placement0bbaaa_excluded sector1placement0bbaab_excluded

private theorem sector1placement0bbab_excluded : Excluded (pack [84, 98] [274] [84, 98, 140, 161, 266, 273] [76] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 7 8 13 17 13 17 8) (by decide +kernel)

private theorem sector1placement0bba_excluded : Excluded (pack [84, 98, 140, 161, 266, 273] [274] [84, 98, 140, 161, 266, 273] [76] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 0 6 sector1placement0bbaa_excluded sector1placement0bbab_excluded

private theorem sector1placement0bbbaaaaaa_excluded : Excluded (pack [84] [274] [98, 140, 266] [97] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 2 1 (.split 4 1 (.split 5 1 (.split 5 0 (.double 5 6 11 1 12 10 16) (.split 5 4 (.double 5 6 12 1 12 17 16) (.split 4 0 (.double 8 10 13 2 11 7 16) (.double 8 10 11 2 11 17 14)))) (.double 8 10 15 2 11 7 11)) (.double 7 8 15 17 15 17 8)) (.split 4 7 (.split 5 1 (.split 5 4 (.split 4 1 (.double 9 13 15 17 15 17 13) (.double 8 10 13 2 11 7 15)) (.double 5 6 12 1 12 17 15)) (.double 5 6 11 1 12 10 15)) (.double 5 6 10 1 12 17 15))) (by decide +kernel)

private theorem sector1placement0bbbaaaaab_excluded : Excluded (pack [84] [274] [84] [97] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 0 (.split 5 0 (.split 5 1 (.double 5 6 11 1 12 10 16) (.split 5 3 (.double 5 6 12 1 12 17 16) (.split 4 1 (.double 8 10 13 2 11 7 16) (.double 8 10 11 2 11 17 15)))) (.double 8 10 14 2 11 7 11)) (.double 7 8 14 17 14 17 8)) (by decide +kernel)

private theorem sector1placement0bbbaaaaa_excluded : Excluded (pack [84] [274] [84, 98, 140, 266] [97] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 4 sector1placement0bbbaaaaaa_excluded sector1placement0bbbaaaaab_excluded

private theorem sector1placement0bbbaaaab_excluded : Excluded (pack [84] [274] [161, 273] [97] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 6 (.split 5 0 (.split 5 3 (.split 4 0 (.double 9 13 14 17 14 17 13) (.double 8 10 13 2 11 7 14)) (.double 5 6 12 1 12 17 14)) (.double 5 6 11 1 12 10 14)) (.double 5 6 10 1 12 17 14)) (by decide +kernel)

private theorem sector1placement0bbbaaaa_excluded : Excluded (pack [84] [274] [84, 98, 140, 161, 266, 273] [97] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector1placement0bbbaaaaa_excluded sector1placement0bbbaaaab_excluded

private theorem sector1placement0bbbaaabaaa_excluded : Excluded (pack [98] [274] [98, 140, 266] [97] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 2 1 (.split 4 1 (.split 5 0 (.split 5 1 (.split 5 3 (.split 4 0 (.double 8 10 11 2 11 17 16) (.double 8 10 13 2 11 7 14)) (.double 6 5 12 1 12 17 14)) (.double 8 10 15 2 11 7 11)) (.double 6 5 11 1 12 10 14)) (.double 7 8 15 17 15 17 8)) (.split 4 4 (.split 5 4 (.split 5 1 (.double 5 6 13 1 12 9 15) (.split 4 1 (.double 10 8 11 2 11 17 15) (.double 8 10 11 2 11 17 15))) (.double 5 6 12 1 12 17 15)) (.double 5 6 9 1 12 17 15))) (by decide +kernel)

private theorem sector1placement0bbbaaabaab_excluded : Excluded (pack [98] [274] [84] [97] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 0 (.split 5 0 (.split 5 1 (.split 5 3 (.double 6 5 12 1 12 17 15) (.split 4 1 (.double 8 10 11 2 11 17 16) (.double 8 10 13 2 11 7 15))) (.double 6 5 11 1 12 10 15)) (.double 8 10 14 2 11 7 11)) (.double 7 8 14 17 14 17 8)) (by decide +kernel)

private theorem sector1placement0bbbaaabaa_excluded : Excluded (pack [98] [274] [84, 98, 140, 266] [97] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 4 sector1placement0bbbaaabaaa_excluded sector1placement0bbbaaabaab_excluded

private theorem sector1placement0bbbaaabab_excluded : Excluded (pack [98] [274] [161, 273] [97] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 3 (.split 5 3 (.split 5 0 (.double 5 6 13 1 12 9 14) (.split 4 0 (.double 10 8 11 2 11 17 14) (.double 8 10 11 2 11 17 14))) (.double 5 6 12 1 12 17 14)) (.double 5 6 9 1 12 17 14)) (by decide +kernel)

private theorem sector1placement0bbbaaaba_excluded : Excluded (pack [98] [274] [84, 98, 140, 161, 266, 273] [97] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector1placement0bbbaaabaa_excluded sector1placement0bbbaaabab_excluded

private theorem sector1placement0bbbaaabbaa_excluded : Excluded (pack [266] [274] [98, 140, 266] [97] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 2 1 (.split 4 0 (.split 5 0 (.split 5 1 (.split 5 3 (.split 4 1 (.double 8 10 11 2 11 17 16) (.double 6 5 15 1 12 8 12)) (.double 6 5 12 1 12 17 14)) (.double 10 8 15 2 11 7 11)) (.double 6 5 11 1 12 8 14)) (.double 6 5 8 1 12 17 14)) (.split 4 4 (.split 5 4 (.split 5 1 (.double 5 6 13 1 12 9 15) (.split 4 1 (.double 10 8 11 2 11 17 15) (.double 8 10 11 2 11 17 15))) (.double 5 6 12 1 12 17 15)) (.double 5 6 9 1 12 17 15))) (by decide +kernel)

private theorem sector1placement0bbbaaabbab_excluded : Excluded (pack [266] [274] [84] [97] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 1 (.split 5 0 (.split 5 1 (.split 5 3 (.double 6 5 12 1 12 17 15) (.split 4 0 (.double 8 10 11 2 11 17 16) (.double 6 5 14 1 12 8 12))) (.double 6 5 11 1 12 8 15)) (.double 10 8 14 2 11 7 11)) (.double 6 5 8 1 12 17 15)) (by decide +kernel)

private theorem sector1placement0bbbaaabba_excluded : Excluded (pack [266] [274] [84, 98, 140, 266] [97] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 4 sector1placement0bbbaaabbaa_excluded sector1placement0bbbaaabbab_excluded

private theorem sector1placement0bbbaaabbb_excluded : Excluded (pack [266] [274] [161, 273] [97] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 3 (.split 5 3 (.split 5 0 (.double 5 6 13 1 12 9 14) (.split 4 0 (.double 10 8 11 2 11 17 14) (.double 8 10 11 2 11 17 14))) (.double 5 6 12 1 12 17 14)) (.double 5 6 9 1 12 17 14)) (by decide +kernel)

private theorem sector1placement0bbbaaabb_excluded : Excluded (pack [266] [274] [84, 98, 140, 161, 266, 273] [97] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector1placement0bbbaaabba_excluded sector1placement0bbbaaabbb_excluded

private theorem sector1placement0bbbaaab_excluded : Excluded (pack [98, 266] [274] [84, 98, 140, 161, 266, 273] [97] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 0 3 sector1placement0bbbaaaba_excluded sector1placement0bbbaaabb_excluded

private theorem sector1placement0bbbaaa_excluded : Excluded (pack [84, 98, 266] [274] [84, 98, 140, 161, 266, 273] [97] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 0 1 sector1placement0bbbaaaa_excluded sector1placement0bbbaaab_excluded

private theorem sector1placement0bbbaabaa_excluded : Excluded (pack [273] [274] [98, 140, 266] [97] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 2 1 (.split 4 2 (.split 5 1 (.split 5 0 (.double 5 6 11 1 12 8 16) (.split 5 4 (.double 5 6 12 1 12 17 16) (.split 4 0 (.double 5 6 15 1 12 8 12) (.double 8 10 11 2 11 17 14)))) (.double 10 8 15 2 11 7 11)) (.double 5 6 8 1 12 17 16)) (.split 4 1 (.split 5 1 (.split 5 4 (.split 4 4 (.double 10 8 13 2 11 7 15) (.double 9 13 15 17 15 17 13)) (.double 5 6 12 1 12 17 15)) (.double 5 6 11 1 12 8 15)) (.double 5 6 8 1 12 17 15))) (by decide +kernel)

private theorem sector1placement0bbbaabab_excluded : Excluded (pack [273] [274] [84] [97] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 2 (.split 5 0 (.split 5 1 (.double 5 6 11 1 12 8 16) (.split 5 3 (.double 5 6 12 1 12 17 16) (.split 4 0 (.double 8 10 11 2 11 17 15) (.double 5 6 14 1 12 8 12)))) (.double 10 8 14 2 11 7 11)) (.double 5 6 8 1 12 17 16)) (by decide +kernel)

private theorem sector1placement0bbbaaba_excluded : Excluded (pack [273] [274] [84, 98, 140, 266] [97] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 4 sector1placement0bbbaabaa_excluded sector1placement0bbbaabab_excluded

private theorem sector1placement0bbbaabb_excluded : Excluded (pack [273] [274] [161, 273] [97] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 0 (.split 5 0 (.split 5 3 (.split 4 3 (.double 10 8 13 2 11 7 14) (.double 9 13 14 17 14 17 13)) (.double 5 6 12 1 12 17 14)) (.double 5 6 11 1 12 8 14)) (.double 5 6 8 1 12 17 14)) (by decide +kernel)

private theorem sector1placement0bbbaab_excluded : Excluded (pack [273] [274] [84, 98, 140, 161, 266, 273] [97] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector1placement0bbbaaba_excluded sector1placement0bbbaabb_excluded

private theorem sector1placement0bbbaa_excluded : Excluded (pack [84, 98, 266, 273] [274] [84, 98, 140, 161, 266, 273] [97] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 0 0 sector1placement0bbbaaa_excluded sector1placement0bbbaab_excluded

private theorem sector1placement0bbbab_excluded : Excluded (pack [140, 161] [274] [84, 98, 140, 161, 266, 273] [97] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 7 9 13 17 13 17 9) (by decide +kernel)

private theorem sector1placement0bbba_excluded : Excluded (pack [84, 98, 140, 161, 266, 273] [274] [84, 98, 140, 161, 266, 273] [97] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 0 7 sector1placement0bbbaa_excluded sector1placement0bbbab_excluded

private theorem sector1placement0bbbbaaaaaa_excluded : Excluded (pack [84] [274] [98, 140, 266] [265] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 2 1 (.split 4 1 (.split 5 0 (.split 5 1 (.split 5 3 (.split 4 0 (.double 8 9 11 2 11 17 16) (.double 8 9 13 2 11 7 14)) (.double 6 5 12 1 12 17 14)) (.double 8 9 15 2 11 7 11)) (.double 6 5 11 1 12 9 14)) (.double 7 8 15 17 15 17 8)) (.split 4 7 (.split 5 4 (.split 5 1 (.double 5 6 13 1 12 10 15) (.split 4 1 (.double 9 8 11 2 11 17 15) (.double 8 9 11 2 11 17 15))) (.double 5 6 12 1 12 17 15)) (.double 5 6 10 1 12 17 15))) (by decide +kernel)

private theorem sector1placement0bbbbaaaaab_excluded : Excluded (pack [84] [274] [84] [265] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 0 (.split 5 0 (.split 5 1 (.split 5 3 (.double 6 5 12 1 12 17 15) (.split 4 1 (.double 8 9 11 2 11 17 16) (.double 8 9 13 2 11 7 15))) (.double 6 5 11 1 12 9 15)) (.double 8 9 14 2 11 7 11)) (.double 7 8 14 17 14 17 8)) (by decide +kernel)

private theorem sector1placement0bbbbaaaaa_excluded : Excluded (pack [84] [274] [84, 98, 140, 266] [265] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 4 sector1placement0bbbbaaaaaa_excluded sector1placement0bbbbaaaaab_excluded

private theorem sector1placement0bbbbaaaab_excluded : Excluded (pack [84] [274] [161, 273] [265] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 6 (.split 5 3 (.split 5 0 (.double 5 6 13 1 12 10 14) (.split 4 0 (.double 9 8 11 2 11 17 14) (.double 8 9 11 2 11 17 14))) (.double 5 6 12 1 12 17 14)) (.double 5 6 10 1 12 17 14)) (by decide +kernel)

private theorem sector1placement0bbbbaaaa_excluded : Excluded (pack [84] [274] [84, 98, 140, 161, 266, 273] [265] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector1placement0bbbbaaaaa_excluded sector1placement0bbbbaaaab_excluded

private theorem sector1placement0bbbbaaabaa_excluded : Excluded (pack [140] [274] [98, 140, 266] [265] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 2 1 (.split 4 0 (.split 5 0 (.split 5 1 (.split 5 3 (.split 4 1 (.double 8 9 11 2 11 17 16) (.double 6 5 15 1 12 8 12)) (.double 6 5 12 1 12 17 14)) (.double 9 8 15 2 11 7 11)) (.double 6 5 11 1 12 8 14)) (.double 6 5 8 1 12 17 14)) (.split 4 7 (.split 5 4 (.split 5 1 (.double 5 6 13 1 12 10 15) (.split 4 1 (.double 9 8 11 2 11 17 15) (.double 8 9 11 2 11 17 15))) (.double 5 6 12 1 12 17 15)) (.double 5 6 10 1 12 17 15))) (by decide +kernel)

private theorem sector1placement0bbbbaaabab_excluded : Excluded (pack [140] [274] [84] [265] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 1 (.split 5 0 (.split 5 1 (.split 5 3 (.double 6 5 12 1 12 17 15) (.split 4 0 (.double 8 9 11 2 11 17 16) (.double 6 5 14 1 12 8 12))) (.double 6 5 11 1 12 8 15)) (.double 9 8 14 2 11 7 11)) (.double 6 5 8 1 12 17 15)) (by decide +kernel)

private theorem sector1placement0bbbbaaaba_excluded : Excluded (pack [140] [274] [84, 98, 140, 266] [265] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 4 sector1placement0bbbbaaabaa_excluded sector1placement0bbbbaaabab_excluded

private theorem sector1placement0bbbbaaabb_excluded : Excluded (pack [140] [274] [161, 273] [265] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 6 (.split 5 3 (.split 5 0 (.double 5 6 13 1 12 10 14) (.split 4 0 (.double 9 8 11 2 11 17 14) (.double 8 9 11 2 11 17 14))) (.double 5 6 12 1 12 17 14)) (.double 5 6 10 1 12 17 14)) (by decide +kernel)

private theorem sector1placement0bbbbaaab_excluded : Excluded (pack [140] [274] [84, 98, 140, 161, 266, 273] [265] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector1placement0bbbbaaaba_excluded sector1placement0bbbbaaabb_excluded

private theorem sector1placement0bbbbaaa_excluded : Excluded (pack [84, 140] [274] [84, 98, 140, 161, 266, 273] [265] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 0 3 sector1placement0bbbbaaaa_excluded sector1placement0bbbbaaab_excluded

private theorem sector1placement0bbbbaabaa_excluded : Excluded (pack [98] [274] [98, 140, 266] [265] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 2 1 (.split 4 1 (.split 5 1 (.split 5 0 (.double 5 6 11 1 12 9 16) (.split 5 4 (.double 5 6 12 1 12 17 16) (.split 4 0 (.double 8 9 13 2 11 7 16) (.double 8 9 11 2 11 17 14)))) (.double 8 9 15 2 11 7 11)) (.double 7 8 15 17 15 17 8)) (.split 4 4 (.split 5 1 (.split 5 4 (.split 4 1 (.double 10 13 15 17 15 17 13) (.double 8 9 13 2 11 7 15)) (.double 5 6 12 1 12 17 15)) (.double 5 6 11 1 12 9 15)) (.double 5 6 9 1 12 17 15))) (by decide +kernel)

private theorem sector1placement0bbbbaabab_excluded : Excluded (pack [98] [274] [84] [265] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 0 (.split 5 0 (.split 5 1 (.double 5 6 11 1 12 9 16) (.split 5 3 (.double 5 6 12 1 12 17 16) (.split 4 1 (.double 8 9 13 2 11 7 16) (.double 8 9 11 2 11 17 15)))) (.double 8 9 14 2 11 7 11)) (.double 7 8 14 17 14 17 8)) (by decide +kernel)

private theorem sector1placement0bbbbaaba_excluded : Excluded (pack [98] [274] [84, 98, 140, 266] [265] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 4 sector1placement0bbbbaabaa_excluded sector1placement0bbbbaabab_excluded

private theorem sector1placement0bbbbaabb_excluded : Excluded (pack [98] [274] [161, 273] [265] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 3 (.split 5 0 (.split 5 3 (.split 4 0 (.double 10 13 14 17 14 17 13) (.double 8 9 13 2 11 7 14)) (.double 5 6 12 1 12 17 14)) (.double 5 6 11 1 12 9 14)) (.double 5 6 9 1 12 17 14)) (by decide +kernel)

private theorem sector1placement0bbbbaab_excluded : Excluded (pack [98] [274] [84, 98, 140, 161, 266, 273] [265] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector1placement0bbbbaaba_excluded sector1placement0bbbbaabb_excluded

private theorem sector1placement0bbbbaa_excluded : Excluded (pack [84, 98, 140] [274] [84, 98, 140, 161, 266, 273] [265] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 0 1 sector1placement0bbbbaaa_excluded sector1placement0bbbbaab_excluded

private theorem sector1placement0bbbbabaa_excluded : Excluded (pack [161] [274] [98, 140, 266] [265] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 2 1 (.split 4 2 (.split 5 1 (.split 5 0 (.double 5 6 11 1 12 8 16) (.split 5 4 (.double 5 6 12 1 12 17 16) (.split 4 0 (.double 5 6 15 1 12 8 12) (.double 8 9 11 2 11 17 14)))) (.double 9 8 15 2 11 7 11)) (.double 5 6 8 1 12 17 16)) (.split 4 1 (.split 5 1 (.split 5 4 (.split 4 4 (.double 10 13 15 17 15 17 13) (.double 9 8 13 2 11 7 15)) (.double 5 6 12 1 12 17 15)) (.double 5 6 11 1 12 8 15)) (.double 5 6 8 1 12 17 15))) (by decide +kernel)

private theorem sector1placement0bbbbabab_excluded : Excluded (pack [161] [274] [84] [265] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 2 (.split 5 0 (.split 5 1 (.double 5 6 11 1 12 8 16) (.split 5 3 (.double 5 6 12 1 12 17 16) (.split 4 0 (.double 8 9 11 2 11 17 15) (.double 5 6 14 1 12 8 12)))) (.double 9 8 14 2 11 7 11)) (.double 5 6 8 1 12 17 16)) (by decide +kernel)

private theorem sector1placement0bbbbaba_excluded : Excluded (pack [161] [274] [84, 98, 140, 266] [265] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 4 sector1placement0bbbbabaa_excluded sector1placement0bbbbabab_excluded

private theorem sector1placement0bbbbabb_excluded : Excluded (pack [161] [274] [161, 273] [265] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 0 (.split 5 0 (.split 5 3 (.split 4 3 (.double 10 13 14 17 14 17 13) (.double 9 8 13 2 11 7 14)) (.double 5 6 12 1 12 17 14)) (.double 5 6 11 1 12 8 14)) (.double 5 6 8 1 12 17 14)) (by decide +kernel)

private theorem sector1placement0bbbbab_excluded : Excluded (pack [161] [274] [84, 98, 140, 161, 266, 273] [265] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector1placement0bbbbaba_excluded sector1placement0bbbbabb_excluded

private theorem sector1placement0bbbba_excluded : Excluded (pack [84, 98, 140, 161] [274] [84, 98, 140, 161, 266, 273] [265] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 0 0 sector1placement0bbbbaa_excluded sector1placement0bbbbab_excluded

private theorem sector1placement0bbbbb_excluded : Excluded (pack [266, 273] [274] [84, 98, 140, 161, 266, 273] [265] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 7 10 13 17 13 17 10) (by decide +kernel)

private theorem sector1placement0bbbb_excluded : Excluded (pack [84, 98, 140, 161, 266, 273] [274] [84, 98, 140, 161, 266, 273] [265] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 0 8 sector1placement0bbbba_excluded sector1placement0bbbbb_excluded

private theorem sector1placement0bbb_excluded : Excluded (pack [84, 98, 140, 161, 266, 273] [274] [84, 98, 140, 161, 266, 273] [97, 265] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 3 sector1placement0bbba_excluded sector1placement0bbbb_excluded

private theorem sector1placement0bb_excluded : Excluded (pack [84, 98, 140, 161, 266, 273] [274] [84, 98, 140, 161, 266, 273] [76, 97, 265] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 0 sector1placement0bba_excluded sector1placement0bbb_excluded

private theorem sector1placement0b_excluded : Excluded (pack [84, 98, 140, 161, 266, 273] [162, 274] [84, 98, 140, 161, 266, 273] [76, 97, 265] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 1 4 sector1placement0ba_excluded sector1placement0bb_excluded

private theorem sector1placement0_excluded : Excluded (pack [84, 98, 140, 161, 266, 273] [148, 162, 274] [84, 98, 140, 161, 266, 273] [76, 97, 265] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 1 1 sector1placement0a_excluded sector1placement0b_excluded

private theorem sector1placement0_result : Excluded (placementChoices sector1placement0) := by
  have hc : placementChoices sector1placement0 = (pack [84, 98, 140, 161, 266, 273] [148, 162, 274] [84, 98, 140, 161, 266, 273] [76, 97, 265] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) := by
    funext k
    fin_cases k <;> cbv
  rw [hc]
  exact sector1placement0_excluded

private def sector1placement1 : List PlacedArc := [((0,1),2), ((1,0),3)]
private theorem sector1placement1_result : Excluded (placementChoices sector1placement1) :=
  verify_sound (cert := .empty 1) (by cbv)

private def sector1placement2 : List PlacedArc := [((0,1),3), ((1,0),2)]
private theorem sector1placement2_result : Excluded (placementChoices sector1placement2) :=
  verify_sound (cert := .empty 1) (by cbv)

private def sector1placement3 : List PlacedArc := [((0,1),3), ((1,0),3)]
private theorem sector1placement3aaaaaa_excluded : Excluded (pack [140] [84, 98, 140, 266] [148] [84, 98, 140, 161, 266, 273] [76] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 1 4 (.split 1 1 (.split 3 0 (.split 5 1 (.split 5 0 (.double 6 7 16 1 15 8 11) (.split 3 3 (.double 10 9 11 2 14 17 14) (.double 9 10 11 2 14 17 14))) (.double 6 7 11 1 15 17 15)) (.double 6 7 8 1 15 17 11)) (.split 3 7 (.split 5 3 (.split 5 4 (.double 5 12 16 17 16 17 12) (.split 3 1 (.double 7 6 12 1 15 9 15) (.double 6 7 12 1 15 8 15))) (.double 10 9 12 2 14 5 14)) (.double 5 10 12 17 12 17 10))) (.split 3 1 (.split 5 0 (.split 5 1 (.split 5 3 (.double 6 7 12 1 15 17 15) (.split 3 0 (.double 6 7 13 1 15 8 15) (.double 8 11 16 17 16 17 11))) (.double 7 6 11 1 15 17 15)) (.double 7 6 14 1 15 9 11)) (.double 6 7 8 1 15 17 12))) (by decide +kernel)

private theorem sector1placement3aaaaab_excluded : Excluded (pack [140] [161, 273] [148] [84, 98, 140, 161, 266, 273] [76] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 3 6 (.split 5 0 (.split 5 1 (.double 5 11 16 17 16 17 11) (.split 3 0 (.double 7 6 11 1 15 9 15) (.double 6 7 11 1 15 8 15))) (.double 10 9 11 2 14 5 14)) (.double 5 10 11 17 11 17 10)) (by decide +kernel)

private theorem sector1placement3aaaaa_excluded : Excluded (pack [140] [84, 98, 140, 161, 266, 273] [148] [84, 98, 140, 161, 266, 273] [76] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 1 0 sector1placement3aaaaaa_excluded sector1placement3aaaaab_excluded

private theorem sector1placement3aaaabaa_excluded : Excluded (pack [98] [84, 98, 140, 266] [148] [84, 98, 140, 161, 266, 273] [76] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 1 4 (.split 1 1 (.split 3 1 (.split 5 0 (.split 5 1 (.split 5 3 (.double 7 6 12 1 15 17 15) (.split 3 0 (.double 7 6 13 1 15 8 15) (.double 8 11 16 17 16 17 11))) (.double 6 7 11 1 15 17 15)) (.double 6 7 14 1 15 10 11)) (.double 7 6 8 1 15 17 12)) (.split 3 4 (.split 5 3 (.split 5 4 (.double 5 12 16 17 16 17 12) (.split 3 1 (.double 6 7 12 1 15 10 15) (.double 7 6 12 1 15 8 15))) (.double 9 10 12 2 14 5 14)) (.double 5 9 12 17 12 17 9))) (.split 3 0 (.split 5 1 (.split 5 0 (.double 7 6 16 1 15 8 11) (.split 3 3 (.double 10 9 11 2 14 17 14) (.double 9 10 11 2 14 17 14))) (.double 7 6 11 1 15 17 15)) (.double 7 6 8 1 15 17 11))) (by decide +kernel)

private theorem sector1placement3aaaabab_excluded : Excluded (pack [98] [161, 273] [148] [84, 98, 140, 161, 266, 273] [76] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 3 3 (.split 5 0 (.split 5 1 (.double 5 11 16 17 16 17 11) (.split 3 0 (.double 6 7 11 1 15 10 15) (.double 7 6 11 1 15 8 15))) (.double 9 10 11 2 14 5 14)) (.double 5 9 11 17 11 17 9)) (by decide +kernel)

private theorem sector1placement3aaaaba_excluded : Excluded (pack [98] [84, 98, 140, 161, 266, 273] [148] [84, 98, 140, 161, 266, 273] [76] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 1 0 sector1placement3aaaabaa_excluded sector1placement3aaaabab_excluded

private theorem sector1placement3aaaabba_excluded : Excluded (pack [266] [84, 98, 140, 266] [148] [84, 98, 140, 161, 266, 273] [76] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 1 4 (.split 1 1 (.split 3 0 (.split 5 1 (.split 5 0 (.double 6 7 16 1 15 8 11) (.split 3 3 (.double 10 9 11 2 14 17 14) (.double 9 10 11 2 14 17 14))) (.double 6 7 11 1 15 17 15)) (.double 6 7 8 1 15 17 11)) (.split 3 4 (.split 5 3 (.split 5 4 (.double 5 12 16 17 16 17 12) (.split 3 1 (.double 7 6 12 1 15 10 15) (.double 6 7 12 1 15 8 15))) (.double 9 10 12 2 14 5 14)) (.double 5 9 12 17 12 17 9))) (.split 3 1 (.split 5 0 (.split 5 1 (.split 5 3 (.double 6 7 12 1 15 17 15) (.split 3 0 (.double 6 7 13 1 15 8 15) (.double 8 11 16 17 16 17 11))) (.double 7 6 11 1 15 17 15)) (.double 7 6 14 1 15 10 11)) (.double 6 7 8 1 15 17 12))) (by decide +kernel)

private theorem sector1placement3aaaabbb_excluded : Excluded (pack [266] [161, 273] [148] [84, 98, 140, 161, 266, 273] [76] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 3 3 (.split 5 0 (.split 5 1 (.double 5 11 16 17 16 17 11) (.split 3 0 (.double 7 6 11 1 15 10 15) (.double 6 7 11 1 15 8 15))) (.double 9 10 11 2 14 5 14)) (.double 5 9 11 17 11 17 9)) (by decide +kernel)

private theorem sector1placement3aaaabb_excluded : Excluded (pack [266] [84, 98, 140, 161, 266, 273] [148] [84, 98, 140, 161, 266, 273] [76] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 1 0 sector1placement3aaaabba_excluded sector1placement3aaaabbb_excluded

private theorem sector1placement3aaaab_excluded : Excluded (pack [98, 266] [84, 98, 140, 161, 266, 273] [148] [84, 98, 140, 161, 266, 273] [76] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 0 3 sector1placement3aaaaba_excluded sector1placement3aaaabb_excluded

private theorem sector1placement3aaaa_excluded : Excluded (pack [98, 140, 266] [84, 98, 140, 161, 266, 273] [148] [84, 98, 140, 161, 266, 273] [76] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 0 1 sector1placement3aaaaa_excluded sector1placement3aaaab_excluded

private theorem sector1placement3aaaba_excluded : Excluded (pack [84] [84, 98, 140, 266] [148] [84, 98, 140, 161, 266, 273] [76] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 1 4 (.split 1 1 (.split 3 1 (.split 5 0 (.split 5 1 (.split 5 3 (.double 7 6 12 1 15 17 15) (.split 3 0 (.double 7 6 13 1 15 8 15) (.double 8 11 16 17 16 17 11))) (.double 6 7 11 1 15 17 15)) (.double 6 7 14 1 15 9 11)) (.double 7 6 8 1 15 17 12)) (.split 3 7 (.split 5 3 (.split 5 4 (.double 5 12 16 17 16 17 12) (.split 3 1 (.double 6 7 12 1 15 9 15) (.double 7 6 12 1 15 8 15))) (.double 10 9 12 2 14 5 14)) (.double 5 10 12 17 12 17 10))) (.split 3 0 (.split 5 1 (.split 5 0 (.double 7 6 16 1 15 8 11) (.split 3 3 (.double 10 9 11 2 14 17 14) (.double 9 10 11 2 14 17 14))) (.double 7 6 11 1 15 17 15)) (.double 7 6 8 1 15 17 11))) (by decide +kernel)

private theorem sector1placement3aaabb_excluded : Excluded (pack [84] [161, 273] [148] [84, 98, 140, 161, 266, 273] [76] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 3 6 (.split 5 0 (.split 5 1 (.double 5 11 16 17 16 17 11) (.split 3 0 (.double 6 7 11 1 15 9 15) (.double 7 6 11 1 15 8 15))) (.double 10 9 11 2 14 5 14)) (.double 5 10 11 17 11 17 10)) (by decide +kernel)

private theorem sector1placement3aaab_excluded : Excluded (pack [84] [84, 98, 140, 161, 266, 273] [148] [84, 98, 140, 161, 266, 273] [76] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 1 0 sector1placement3aaaba_excluded sector1placement3aaabb_excluded

private theorem sector1placement3aaa_excluded : Excluded (pack [84, 98, 140, 266] [84, 98, 140, 161, 266, 273] [148] [84, 98, 140, 161, 266, 273] [76] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 0 4 sector1placement3aaaa_excluded sector1placement3aaab_excluded

private theorem sector1placement3aab_excluded : Excluded (pack [161, 273] [84, 98, 140, 161, 266, 273] [148] [84, 98, 140, 161, 266, 273] [76] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 8 16 17 16 17 8) (by decide +kernel)

private theorem sector1placement3aa_excluded : Excluded (pack [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [148] [84, 98, 140, 161, 266, 273] [76] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 0 0 sector1placement3aaa_excluded sector1placement3aab_excluded

private theorem sector1placement3abaaaaa_excluded : Excluded (pack [84] [84, 98, 140, 266] [148] [84, 98, 140, 161, 266, 273] [97] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 1 4 (.split 1 1 (.split 3 1 (.split 5 1 (.split 5 0 (.double 6 7 16 1 15 9 11) (.split 5 4 (.split 3 0 (.double 7 6 13 1 15 8 15) (.double 8 10 11 2 14 17 14)) (.double 5 13 16 17 16 17 13))) (.double 6 7 11 1 15 17 15)) (.double 7 6 8 1 15 17 12)) (.split 3 7 (.split 5 3 (.split 5 4 (.double 5 12 16 17 16 17 12) (.split 3 1 (.double 6 7 12 1 15 9 15) (.double 7 6 12 1 15 8 15))) (.double 10 8 12 2 14 5 14)) (.double 5 10 12 17 12 17 10))) (.split 3 0 (.split 5 0 (.split 5 1 (.split 3 3 (.double 10 8 16 2 14 5 11) (.double 9 11 16 17 16 17 11)) (.double 7 6 11 1 15 17 15)) (.double 7 6 14 1 15 8 11)) (.double 7 6 8 1 15 17 11))) (by decide +kernel)

private theorem sector1placement3abaaaab_excluded : Excluded (pack [84] [161, 273] [148] [84, 98, 140, 161, 266, 273] [97] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 3 6 (.split 5 0 (.split 5 1 (.double 5 11 16 17 16 17 11) (.split 3 0 (.double 6 7 11 1 15 9 15) (.double 7 6 11 1 15 8 15))) (.double 10 8 11 2 14 5 14)) (.double 5 10 11 17 11 17 10)) (by decide +kernel)

private theorem sector1placement3abaaaa_excluded : Excluded (pack [84] [84, 98, 140, 161, 266, 273] [148] [84, 98, 140, 161, 266, 273] [97] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 1 0 sector1placement3abaaaaa_excluded sector1placement3abaaaab_excluded

private theorem sector1placement3abaaabaaa_excluded : Excluded (pack [161] [98, 140, 266] [148] [84, 98, 140, 161, 266, 273] [97] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 1 1 (.split 3 2 (.split 5 0 (.split 5 1 (.split 5 3 (.double 7 6 12 1 15 17 15) (.split 3 0 (.double 8 10 12 2 14 17 14) (.double 8 10 16 2 14 5 11))) (.double 6 7 11 1 15 17 15)) (.double 6 7 14 1 15 10 11)) (.double 5 8 13 17 13 17 8)) (.split 3 1 (.split 5 3 (.split 5 4 (.double 5 12 16 17 16 17 12) (.split 3 4 (.double 6 7 12 1 15 10 15) (.double 7 6 12 1 15 9 15))) (.double 8 10 12 2 14 5 14)) (.double 5 8 12 17 12 17 8))) (by decide +kernel)

private theorem sector1placement3abaaabaab_excluded : Excluded (pack [161] [84] [148] [84, 98, 140, 161, 266, 273] [97] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 3 2 (.split 5 1 (.split 5 0 (.double 7 6 16 1 15 9 11) (.split 5 4 (.split 3 0 (.double 8 10 16 2 14 5 12) (.double 8 10 11 2 14 17 14)) (.double 5 13 16 17 16 17 13))) (.double 7 6 11 1 15 17 15)) (.double 5 8 13 17 13 17 8)) (by decide +kernel)

private theorem sector1placement3abaaabaa_excluded : Excluded (pack [161] [84, 98, 140, 266] [148] [84, 98, 140, 161, 266, 273] [97] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 1 4 sector1placement3abaaabaaa_excluded sector1placement3abaaabaab_excluded

private theorem sector1placement3abaaabab_excluded : Excluded (pack [161] [161, 273] [148] [84, 98, 140, 161, 266, 273] [97] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 3 0 (.split 5 0 (.split 5 1 (.double 5 11 16 17 16 17 11) (.split 3 3 (.double 6 7 11 1 15 10 15) (.double 7 6 11 1 15 9 15))) (.double 8 10 11 2 14 5 14)) (.double 5 8 11 17 11 17 8)) (by decide +kernel)

private theorem sector1placement3abaaaba_excluded : Excluded (pack [161] [84, 98, 140, 161, 266, 273] [148] [84, 98, 140, 161, 266, 273] [97] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 1 0 sector1placement3abaaabaa_excluded sector1placement3abaaabab_excluded

private theorem sector1placement3abaaabbaa_excluded : Excluded (pack [273] [98, 140, 266] [148] [84, 98, 140, 161, 266, 273] [97] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 1 1 (.split 3 2 (.split 5 1 (.split 5 0 (.double 6 7 16 1 15 9 11) (.split 5 4 (.split 3 0 (.double 8 10 16 2 14 5 12) (.double 8 10 11 2 14 17 14)) (.double 5 13 16 17 16 17 13))) (.double 6 7 11 1 15 17 15)) (.double 5 8 13 17 13 17 8)) (.split 3 1 (.split 5 3 (.split 5 4 (.double 5 12 16 17 16 17 12) (.split 3 4 (.double 7 6 12 1 15 10 15) (.double 6 7 12 1 15 9 15))) (.double 8 10 12 2 14 5 14)) (.double 5 8 12 17 12 17 8))) (by decide +kernel)

private theorem sector1placement3abaaabbab_excluded : Excluded (pack [273] [84] [148] [84, 98, 140, 161, 266, 273] [97] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 3 2 (.split 5 0 (.split 5 1 (.split 5 3 (.double 6 7 12 1 15 17 15) (.split 3 0 (.double 8 10 12 2 14 17 14) (.double 8 10 16 2 14 5 11))) (.double 7 6 11 1 15 17 15)) (.double 7 6 14 1 15 10 11)) (.double 5 8 13 17 13 17 8)) (by decide +kernel)

private theorem sector1placement3abaaabba_excluded : Excluded (pack [273] [84, 98, 140, 266] [148] [84, 98, 140, 161, 266, 273] [97] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 1 4 sector1placement3abaaabbaa_excluded sector1placement3abaaabbab_excluded

private theorem sector1placement3abaaabbb_excluded : Excluded (pack [273] [161, 273] [148] [84, 98, 140, 161, 266, 273] [97] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 3 0 (.split 5 0 (.split 5 1 (.double 5 11 16 17 16 17 11) (.split 3 3 (.double 7 6 11 1 15 10 15) (.double 6 7 11 1 15 9 15))) (.double 8 10 11 2 14 5 14)) (.double 5 8 11 17 11 17 8)) (by decide +kernel)

private theorem sector1placement3abaaabb_excluded : Excluded (pack [273] [84, 98, 140, 161, 266, 273] [148] [84, 98, 140, 161, 266, 273] [97] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 1 0 sector1placement3abaaabba_excluded sector1placement3abaaabbb_excluded

private theorem sector1placement3abaaab_excluded : Excluded (pack [161, 273] [84, 98, 140, 161, 266, 273] [148] [84, 98, 140, 161, 266, 273] [97] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 0 4 sector1placement3abaaaba_excluded sector1placement3abaaabb_excluded

private theorem sector1placement3abaaa_excluded : Excluded (pack [84, 161, 273] [84, 98, 140, 161, 266, 273] [148] [84, 98, 140, 161, 266, 273] [97] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 0 0 sector1placement3abaaaa_excluded sector1placement3abaaab_excluded

private theorem sector1placement3abaaba_excluded : Excluded (pack [140] [84, 98, 140, 266] [148] [84, 98, 140, 161, 266, 273] [97] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 1 4 (.split 1 1 (.split 3 0 (.split 5 0 (.split 5 1 (.split 3 3 (.double 10 8 16 2 14 5 11) (.double 9 11 16 17 16 17 11)) (.double 6 7 11 1 15 17 15)) (.double 6 7 14 1 15 8 11)) (.double 6 7 8 1 15 17 11)) (.split 3 7 (.split 5 3 (.split 5 4 (.double 5 12 16 17 16 17 12) (.split 3 1 (.double 7 6 12 1 15 9 15) (.double 6 7 12 1 15 8 15))) (.double 10 8 12 2 14 5 14)) (.double 5 10 12 17 12 17 10))) (.split 3 1 (.split 5 1 (.split 5 0 (.double 7 6 16 1 15 9 11) (.split 5 4 (.split 3 0 (.double 6 7 13 1 15 8 15) (.double 8 10 11 2 14 17 14)) (.double 5 13 16 17 16 17 13))) (.double 7 6 11 1 15 17 15)) (.double 6 7 8 1 15 17 12))) (by decide +kernel)

private theorem sector1placement3abaabb_excluded : Excluded (pack [140] [161, 273] [148] [84, 98, 140, 161, 266, 273] [97] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 3 6 (.split 5 0 (.split 5 1 (.double 5 11 16 17 16 17 11) (.split 3 0 (.double 7 6 11 1 15 9 15) (.double 6 7 11 1 15 8 15))) (.double 10 8 11 2 14 5 14)) (.double 5 10 11 17 11 17 10)) (by decide +kernel)

private theorem sector1placement3abaab_excluded : Excluded (pack [140] [84, 98, 140, 161, 266, 273] [148] [84, 98, 140, 161, 266, 273] [97] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 1 0 sector1placement3abaaba_excluded sector1placement3abaabb_excluded

private theorem sector1placement3abaa_excluded : Excluded (pack [84, 140, 161, 273] [84, 98, 140, 161, 266, 273] [148] [84, 98, 140, 161, 266, 273] [97] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 0 3 sector1placement3abaaa_excluded sector1placement3abaab_excluded

private theorem sector1placement3abab_excluded : Excluded (pack [98, 266] [84, 98, 140, 161, 266, 273] [148] [84, 98, 140, 161, 266, 273] [97] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 9 16 17 16 17 9) (by decide +kernel)

private theorem sector1placement3aba_excluded : Excluded (pack [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [148] [84, 98, 140, 161, 266, 273] [97] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 0 1 sector1placement3abaa_excluded sector1placement3abab_excluded

private theorem sector1placement3abbaaaa_excluded : Excluded (pack [98] [84, 98, 140, 266] [148] [84, 98, 140, 161, 266, 273] [265] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 1 4 (.split 1 1 (.split 3 1 (.split 5 1 (.split 5 0 (.double 6 7 16 1 15 10 11) (.split 5 4 (.split 3 0 (.double 7 6 13 1 15 8 15) (.double 8 9 11 2 14 17 14)) (.double 5 13 16 17 16 17 13))) (.double 6 7 11 1 15 17 15)) (.double 7 6 8 1 15 17 12)) (.split 3 4 (.split 5 3 (.split 5 4 (.double 5 12 16 17 16 17 12) (.split 3 1 (.double 6 7 12 1 15 10 15) (.double 7 6 12 1 15 8 15))) (.double 9 8 12 2 14 5 14)) (.double 5 9 12 17 12 17 9))) (.split 3 0 (.split 5 0 (.split 5 1 (.split 3 3 (.double 10 11 16 17 16 17 11) (.double 9 8 16 2 14 5 11)) (.double 7 6 11 1 15 17 15)) (.double 7 6 14 1 15 8 11)) (.double 7 6 8 1 15 17 11))) (by decide +kernel)

private theorem sector1placement3abbaaab_excluded : Excluded (pack [98] [161, 273] [148] [84, 98, 140, 161, 266, 273] [265] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 3 3 (.split 5 0 (.split 5 1 (.double 5 11 16 17 16 17 11) (.split 3 0 (.double 6 7 11 1 15 10 15) (.double 7 6 11 1 15 8 15))) (.double 9 8 11 2 14 5 14)) (.double 5 9 11 17 11 17 9)) (by decide +kernel)

private theorem sector1placement3abbaaa_excluded : Excluded (pack [98] [84, 98, 140, 161, 266, 273] [148] [84, 98, 140, 161, 266, 273] [265] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 1 0 sector1placement3abbaaaa_excluded sector1placement3abbaaab_excluded

private theorem sector1placement3abbaabaaa_excluded : Excluded (pack [161] [98, 140, 266] [148] [84, 98, 140, 161, 266, 273] [265] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 1 1 (.split 3 2 (.split 5 1 (.split 5 0 (.double 6 7 16 1 15 10 11) (.split 5 4 (.split 3 0 (.double 8 9 16 2 14 5 12) (.double 8 9 11 2 14 17 14)) (.double 5 13 16 17 16 17 13))) (.double 6 7 11 1 15 17 15)) (.double 5 8 13 17 13 17 8)) (.split 3 1 (.split 5 3 (.split 5 4 (.double 5 12 16 17 16 17 12) (.split 3 4 (.double 6 7 12 1 15 10 15) (.double 7 6 12 1 15 9 15))) (.double 8 9 12 2 14 5 14)) (.double 5 8 12 17 12 17 8))) (by decide +kernel)


end DegreeFour
