/- GID: D5/S3/Combinatorics/Graph/Distances/RadialMoore/DegreeFour/EmptySector1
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
private def sector0placement0 : List PlacedArc := []
private theorem sector0placement0aaaaaaaaaaaaa_excluded : Excluded (pack [140] [140] [140] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 0 (.split 5 0 (.split 4 4 (.split 4 8 (.split 5 4 (.split 5 8 (.split 4 1 (.split 5 1 (.double 5 8 15 13 16 10 13) (.double 5 8 12 13 16 10 16)) (.split 5 1 (.double 8 13 15 17 15 17 13) (.double 5 12 14 10 16 10 13))) (.double 5 13 16 17 16 17 13)) (.double 7 12 15 17 15 17 12)) (.double 5 10 16 17 16 17 10)) (.double 7 9 15 17 15 17 9)) (.double 6 11 14 17 14 17 11)) (.double 6 8 14 17 14 17 8)) (by decide +kernel)

private theorem sector0placement0aaaaaaaaaaaabaa_excluded : Excluded (pack [140] [140] [98, 266] [140] [84, 98, 266, 273] [84, 98, 266, 273]) :=
  verify_sound (cert := .split 2 3 (.split 4 2 (.split 4 3 (.split 5 2 (.split 5 3 (.split 4 0 (.split 5 0 (.double 5 8 14 13 15 10 13) (.double 5 8 12 13 15 10 15)) (.split 5 0 (.double 8 13 14 17 14 17 13) (.double 5 12 16 10 15 10 13))) (.double 7 12 14 17 14 17 12)) (.double 6 11 16 17 16 17 11)) (.double 7 9 14 17 14 17 9)) (.double 6 8 16 17 16 17 8)) (.split 4 0 (.split 4 5 (.split 5 0 (.split 5 5 (.split 4 1 (.split 5 1 (.double 5 12 14 10 15 10 13) (.double 8 13 16 17 16 17 13)) (.split 5 1 (.double 5 8 12 13 15 10 15) (.double 5 8 16 13 15 10 13))) (.double 7 12 16 17 16 17 12)) (.double 6 11 14 17 14 17 11)) (.double 7 9 16 17 16 17 9)) (.double 6 8 14 17 14 17 8))) (by decide +kernel)

private theorem sector0placement0aaaaaaaaaaaabab_excluded : Excluded (pack [140] [140] [98, 266] [140] [84, 98, 266, 273] [140, 161]) :=
  verify_sound (cert := .double 5 13 15 17 15 17 13) (by decide +kernel)

private theorem sector0placement0aaaaaaaaaaaaba_excluded : Excluded (pack [140] [140] [98, 266] [140] [84, 98, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 7 sector0placement0aaaaaaaaaaaabaa_excluded sector0placement0aaaaaaaaaaaabab_excluded

private theorem sector0placement0aaaaaaaaaaaabb_excluded : Excluded (pack [140] [140] [98, 266] [140] [140, 161] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 10 15 17 15 17 10) (by decide +kernel)

private theorem sector0placement0aaaaaaaaaaaab_excluded : Excluded (pack [140] [140] [98, 266] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 7 sector0placement0aaaaaaaaaaaaba_excluded sector0placement0aaaaaaaaaaaabb_excluded

private theorem sector0placement0aaaaaaaaaaaa_excluded : Excluded (pack [140] [140] [98, 140, 266] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 1 sector0placement0aaaaaaaaaaaaa_excluded sector0placement0aaaaaaaaaaaab_excluded

private theorem sector0placement0aaaaaaaaaaab_excluded : Excluded (pack [140] [140] [84] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 1 (.split 5 1 (.split 4 3 (.split 4 8 (.split 5 3 (.split 5 8 (.split 4 0 (.split 5 0 (.double 5 8 14 13 16 10 13) (.double 5 8 12 13 16 10 16)) (.split 5 0 (.double 8 13 14 17 14 17 13) (.double 5 12 15 10 16 10 13))) (.double 5 13 16 17 16 17 13)) (.double 7 12 14 17 14 17 12)) (.double 5 10 16 17 16 17 10)) (.double 7 9 14 17 14 17 9)) (.double 6 11 15 17 15 17 11)) (.double 6 8 15 17 15 17 8)) (by decide +kernel)

private theorem sector0placement0aaaaaaaaaaa_excluded : Excluded (pack [140] [140] [84, 98, 140, 266] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 4 sector0placement0aaaaaaaaaaaa_excluded sector0placement0aaaaaaaaaaab_excluded

private theorem sector0placement0aaaaaaaaaabaa_excluded : Excluded (pack [140] [140] [161, 273] [140] [140, 161, 266, 273] [140, 161, 266, 273]) :=
  verify_sound (cert := .split 2 4 (.split 4 2 (.split 4 4 (.split 5 2 (.split 5 4 (.split 4 0 (.split 5 0 (.double 5 12 16 10 14 10 13) (.double 8 13 15 17 15 17 13)) (.split 5 0 (.double 5 8 12 13 14 10 14) (.double 5 8 15 13 14 10 13))) (.double 7 12 15 17 15 17 12)) (.double 6 11 16 17 16 17 11)) (.double 7 9 15 17 15 17 9)) (.double 6 8 16 17 16 17 8)) (.split 4 1 (.split 4 5 (.split 5 1 (.split 5 5 (.split 4 0 (.split 5 0 (.double 5 12 15 10 14 10 13) (.double 8 13 16 17 16 17 13)) (.split 5 0 (.double 5 8 12 13 14 10 14) (.double 5 8 16 13 14 10 13))) (.double 7 12 16 17 16 17 12)) (.double 6 11 15 17 15 17 11)) (.double 7 9 16 17 16 17 9)) (.double 6 8 15 17 15 17 8))) (by decide +kernel)

private theorem sector0placement0aaaaaaaaaabab_excluded : Excluded (pack [140] [140] [161, 273] [140] [140, 161, 266, 273] [84, 98]) :=
  verify_sound (cert := .double 5 13 14 17 14 17 13) (by decide +kernel)

private theorem sector0placement0aaaaaaaaaaba_excluded : Excluded (pack [140] [140] [161, 273] [140] [140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 6 sector0placement0aaaaaaaaaabaa_excluded sector0placement0aaaaaaaaaabab_excluded

private theorem sector0placement0aaaaaaaaaabb_excluded : Excluded (pack [140] [140] [161, 273] [140] [84, 98] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 10 14 17 14 17 10) (by decide +kernel)

private theorem sector0placement0aaaaaaaaaab_excluded : Excluded (pack [140] [140] [161, 273] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 6 sector0placement0aaaaaaaaaaba_excluded sector0placement0aaaaaaaaaabb_excluded

private theorem sector0placement0aaaaaaaaaa_excluded : Excluded (pack [140] [140] [84, 98, 140, 161, 266, 273] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector0placement0aaaaaaaaaaa_excluded sector0placement0aaaaaaaaaab_excluded

private theorem sector0placement0aaaaaaaaabaaa_excluded : Excluded (pack [140] [140] [140] [98] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 0 (.split 5 0 (.split 4 4 (.split 4 8 (.split 5 4 (.split 5 8 (.split 4 1 (.split 5 1 (.double 5 11 15 10 16 10 13) (.double 8 12 16 17 16 17 12)) (.split 5 1 (.double 5 9 11 13 16 10 16) (.double 5 9 14 13 16 10 13))) (.double 5 13 16 17 16 17 13)) (.double 7 12 15 17 15 17 12)) (.double 5 10 16 17 16 17 10)) (.double 7 9 15 17 15 17 9)) (.double 6 11 14 17 14 17 11)) (.double 6 8 14 17 14 17 8)) (by decide +kernel)

private theorem sector0placement0aaaaaaaaabaabaa_excluded : Excluded (pack [140] [140] [98, 266] [98] [84, 98, 266, 273] [84, 98, 266, 273]) :=
  verify_sound (cert := .split 2 3 (.split 4 2 (.split 4 3 (.split 5 2 (.split 5 3 (.split 4 0 (.split 5 0 (.double 5 11 14 10 15 10 13) (.double 8 12 15 17 15 17 12)) (.split 5 0 (.double 5 9 11 13 15 10 15) (.double 5 9 16 13 15 10 13))) (.double 7 12 14 17 14 17 12)) (.double 6 11 16 17 16 17 11)) (.double 7 9 14 17 14 17 9)) (.double 6 8 16 17 16 17 8)) (.split 4 0 (.split 4 5 (.split 5 0 (.split 5 5 (.split 4 1 (.split 5 1 (.double 5 9 14 13 15 10 13) (.double 5 9 11 13 15 10 15)) (.split 5 1 (.double 8 12 15 17 15 17 12) (.double 5 11 16 10 15 10 13))) (.double 7 12 16 17 16 17 12)) (.double 6 11 14 17 14 17 11)) (.double 7 9 16 17 16 17 9)) (.double 6 8 14 17 14 17 8))) (by decide +kernel)

private theorem sector0placement0aaaaaaaaabaabab_excluded : Excluded (pack [140] [140] [98, 266] [98] [84, 98, 266, 273] [140, 161]) :=
  verify_sound (cert := .double 5 13 15 17 15 17 13) (by decide +kernel)

private theorem sector0placement0aaaaaaaaabaaba_excluded : Excluded (pack [140] [140] [98, 266] [98] [84, 98, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 7 sector0placement0aaaaaaaaabaabaa_excluded sector0placement0aaaaaaaaabaabab_excluded

private theorem sector0placement0aaaaaaaaabaabb_excluded : Excluded (pack [140] [140] [98, 266] [98] [140, 161] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 10 15 17 15 17 10) (by decide +kernel)

private theorem sector0placement0aaaaaaaaabaab_excluded : Excluded (pack [140] [140] [98, 266] [98] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 7 sector0placement0aaaaaaaaabaaba_excluded sector0placement0aaaaaaaaabaabb_excluded

private theorem sector0placement0aaaaaaaaabaa_excluded : Excluded (pack [140] [140] [98, 140, 266] [98] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 1 sector0placement0aaaaaaaaabaaa_excluded sector0placement0aaaaaaaaabaab_excluded

private theorem sector0placement0aaaaaaaaabab_excluded : Excluded (pack [140] [140] [84] [98] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 1 (.split 5 1 (.split 4 3 (.split 4 8 (.split 5 3 (.split 5 8 (.split 4 0 (.split 5 0 (.double 5 11 14 10 16 10 13) (.double 8 12 16 17 16 17 12)) (.split 5 0 (.double 5 9 11 13 16 10 16) (.double 5 9 15 13 16 10 13))) (.double 5 13 16 17 16 17 13)) (.double 7 12 14 17 14 17 12)) (.double 5 10 16 17 16 17 10)) (.double 7 9 14 17 14 17 9)) (.double 6 11 15 17 15 17 11)) (.double 6 8 15 17 15 17 8)) (by decide +kernel)

private theorem sector0placement0aaaaaaaaaba_excluded : Excluded (pack [140] [140] [84, 98, 140, 266] [98] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 4 sector0placement0aaaaaaaaabaa_excluded sector0placement0aaaaaaaaabab_excluded

private theorem sector0placement0aaaaaaaaabbaa_excluded : Excluded (pack [140] [140] [161, 273] [98] [140, 161, 266, 273] [140, 161, 266, 273]) :=
  verify_sound (cert := .split 2 4 (.split 4 2 (.split 4 4 (.split 5 2 (.split 5 4 (.split 4 0 (.split 5 0 (.double 5 9 16 13 14 10 13) (.double 5 9 11 13 14 10 14)) (.split 5 0 (.double 8 12 14 17 14 17 12) (.double 5 11 15 10 14 10 13))) (.double 7 12 15 17 15 17 12)) (.double 6 11 16 17 16 17 11)) (.double 7 9 15 17 15 17 9)) (.double 6 8 16 17 16 17 8)) (.split 4 1 (.split 4 5 (.split 5 1 (.split 5 5 (.split 4 0 (.split 5 0 (.double 5 9 15 13 14 10 13) (.double 5 9 11 13 14 10 14)) (.split 5 0 (.double 8 12 14 17 14 17 12) (.double 5 11 16 10 14 10 13))) (.double 7 12 16 17 16 17 12)) (.double 6 11 15 17 15 17 11)) (.double 7 9 16 17 16 17 9)) (.double 6 8 15 17 15 17 8))) (by decide +kernel)

private theorem sector0placement0aaaaaaaaabbab_excluded : Excluded (pack [140] [140] [161, 273] [98] [140, 161, 266, 273] [84, 98]) :=
  verify_sound (cert := .double 5 13 14 17 14 17 13) (by decide +kernel)

private theorem sector0placement0aaaaaaaaabba_excluded : Excluded (pack [140] [140] [161, 273] [98] [140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 6 sector0placement0aaaaaaaaabbaa_excluded sector0placement0aaaaaaaaabbab_excluded

private theorem sector0placement0aaaaaaaaabbb_excluded : Excluded (pack [140] [140] [161, 273] [98] [84, 98] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 10 14 17 14 17 10) (by decide +kernel)

private theorem sector0placement0aaaaaaaaabb_excluded : Excluded (pack [140] [140] [161, 273] [98] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 6 sector0placement0aaaaaaaaabba_excluded sector0placement0aaaaaaaaabbb_excluded

private theorem sector0placement0aaaaaaaaab_excluded : Excluded (pack [140] [140] [84, 98, 140, 161, 266, 273] [98] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector0placement0aaaaaaaaaba_excluded sector0placement0aaaaaaaaabb_excluded

private theorem sector0placement0aaaaaaaaa_excluded : Excluded (pack [140] [140] [84, 98, 140, 161, 266, 273] [98, 140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 1 sector0placement0aaaaaaaaaa_excluded sector0placement0aaaaaaaaab_excluded

private theorem sector0placement0aaaaaaaab_excluded : Excluded (pack [140] [140] [84, 98, 140, 161, 266, 273] [266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 10 13 17 13 17 10) (by decide +kernel)

private theorem sector0placement0aaaaaaaa_excluded : Excluded (pack [140] [140] [84, 98, 140, 161, 266, 273] [98, 140, 266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 8 sector0placement0aaaaaaaaa_excluded sector0placement0aaaaaaaab_excluded

private theorem sector0placement0aaaaaaab_excluded : Excluded (pack [140] [140] [84, 98, 140, 161, 266, 273] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 7 9 12 17 12 17 9) (by decide +kernel)

private theorem sector0placement0aaaaaaa_excluded : Excluded (pack [140] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 4 sector0placement0aaaaaaaa_excluded sector0placement0aaaaaaab_excluded

private theorem sector0placement0aaaaaab_excluded : Excluded (pack [140] [140] [84, 98, 140, 161, 266, 273] [161, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 6 8 11 17 11 17 8) (by decide +kernel)

private theorem sector0placement0aaaaaa_excluded : Excluded (pack [140] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 0 sector0placement0aaaaaaa_excluded sector0placement0aaaaaab_excluded

private theorem sector0placement0aaaaabaaaaaaaa_excluded : Excluded (pack [140] [98] [140] [98] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 0 (.split 5 1 (.split 4 4 (.split 4 8 (.split 5 5 (.split 5 6 (.split 4 1 (.split 5 0 (.double 5 8 11 12 16 10 16) (.double 5 8 15 12 16 10 12)) (.split 5 0 (.double 5 11 14 10 16 10 12) (.double 8 12 15 17 15 17 12))) (.double 6 13 14 17 14 17 13)) (.double 5 12 16 17 16 17 12)) (.double 5 10 16 17 16 17 10)) (.double 7 9 15 17 15 17 9)) (.double 7 11 15 17 15 17 11)) (.double 6 8 14 17 14 17 8)) (by decide +kernel)

private theorem sector0placement0aaaaabaaaaaaabaa_excluded : Excluded (pack [140] [98] [98, 266] [98] [84, 98, 266, 273] [98, 140, 161, 266]) :=
  verify_sound (cert := .split 2 3 (.split 4 2 (.split 4 3 (.split 5 0 (.split 5 8 (.split 4 0 (.split 5 1 (.double 5 8 14 12 15 10 12) (.double 5 8 11 12 15 10 15)) (.split 5 1 (.double 8 12 14 17 14 17 12) (.double 5 11 16 10 15 10 12))) (.double 6 13 16 17 16 17 13)) (.double 7 11 14 17 14 17 11)) (.double 7 9 14 17 14 17 9)) (.double 6 8 16 17 16 17 8)) (.split 4 0 (.split 4 5 (.split 5 2 (.split 5 6 (.split 4 1 (.split 5 0 (.double 5 11 14 10 15 10 12) (.double 8 12 16 17 16 17 12)) (.split 5 0 (.double 5 8 11 12 15 10 15) (.double 5 8 16 12 15 10 12))) (.double 6 13 14 17 14 17 13)) (.double 7 11 16 17 16 17 11)) (.double 7 9 16 17 16 17 9)) (.double 6 8 14 17 14 17 8))) (by decide +kernel)

private theorem sector0placement0aaaaabaaaaaaabab_excluded : Excluded (pack [140] [98] [98, 266] [98] [84, 98, 266, 273] [84, 273]) :=
  verify_sound (cert := .double 5 12 15 17 15 17 12) (by decide +kernel)

private theorem sector0placement0aaaaabaaaaaaaba_excluded : Excluded (pack [140] [98] [98, 266] [98] [84, 98, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 4 sector0placement0aaaaabaaaaaaabaa_excluded sector0placement0aaaaabaaaaaaabab_excluded

private theorem sector0placement0aaaaabaaaaaaabb_excluded : Excluded (pack [140] [98] [98, 266] [98] [140, 161] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 10 15 17 15 17 10) (by decide +kernel)

private theorem sector0placement0aaaaabaaaaaaab_excluded : Excluded (pack [140] [98] [98, 266] [98] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 7 sector0placement0aaaaabaaaaaaaba_excluded sector0placement0aaaaabaaaaaaabb_excluded

private theorem sector0placement0aaaaabaaaaaaa_excluded : Excluded (pack [140] [98] [98, 140, 266] [98] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 1 sector0placement0aaaaabaaaaaaaa_excluded sector0placement0aaaaabaaaaaaab_excluded

private theorem sector0placement0aaaaabaaaaaab_excluded : Excluded (pack [140] [98] [84] [98] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 1 (.split 5 0 (.split 4 3 (.split 4 8 (.split 5 5 (.split 5 7 (.split 4 0 (.split 5 1 (.double 5 8 11 12 16 10 16) (.double 5 8 14 12 16 10 12)) (.split 5 1 (.double 5 11 15 10 16 10 12) (.double 8 12 14 17 14 17 12))) (.double 6 13 15 17 15 17 13)) (.double 5 12 16 17 16 17 12)) (.double 5 10 16 17 16 17 10)) (.double 7 9 14 17 14 17 9)) (.double 7 11 14 17 14 17 11)) (.double 6 8 15 17 15 17 8)) (by decide +kernel)

private theorem sector0placement0aaaaabaaaaaa_excluded : Excluded (pack [140] [98] [84, 98, 140, 266] [98] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 4 sector0placement0aaaaabaaaaaaa_excluded sector0placement0aaaaabaaaaaab_excluded

private theorem sector0placement0aaaaabaaaaabaa_excluded : Excluded (pack [140] [98] [161, 273] [98] [140, 161, 266, 273] [84, 98, 161, 273]) :=
  verify_sound (cert := .split 2 4 (.split 4 2 (.split 4 4 (.split 5 1 (.split 5 8 (.split 4 0 (.split 5 0 (.double 8 12 15 17 15 17 12) (.double 5 11 16 10 14 10 12)) (.split 5 0 (.double 5 8 15 12 14 10 12) (.double 5 8 11 12 14 10 14))) (.double 6 13 16 17 16 17 13)) (.double 7 11 15 17 15 17 11)) (.double 7 9 15 17 15 17 9)) (.double 6 8 16 17 16 17 8)) (.split 4 1 (.split 4 5 (.split 5 2 (.split 5 7 (.split 4 0 (.split 5 0 (.double 8 12 16 17 16 17 12) (.double 5 11 15 10 14 10 12)) (.split 5 0 (.double 5 8 16 12 14 10 12) (.double 5 8 11 12 14 10 14))) (.double 6 13 15 17 15 17 13)) (.double 7 11 16 17 16 17 11)) (.double 7 9 16 17 16 17 9)) (.double 6 8 15 17 15 17 8))) (by decide +kernel)

private theorem sector0placement0aaaaabaaaaabab_excluded : Excluded (pack [140] [98] [161, 273] [98] [140, 161, 266, 273] [140, 266]) :=
  verify_sound (cert := .double 5 12 14 17 14 17 12) (by decide +kernel)

private theorem sector0placement0aaaaabaaaaaba_excluded : Excluded (pack [140] [98] [161, 273] [98] [140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 3 sector0placement0aaaaabaaaaabaa_excluded sector0placement0aaaaabaaaaabab_excluded

private theorem sector0placement0aaaaabaaaaabb_excluded : Excluded (pack [140] [98] [161, 273] [98] [84, 98] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 10 14 17 14 17 10) (by decide +kernel)

private theorem sector0placement0aaaaabaaaaab_excluded : Excluded (pack [140] [98] [161, 273] [98] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 6 sector0placement0aaaaabaaaaaba_excluded sector0placement0aaaaabaaaaabb_excluded

private theorem sector0placement0aaaaabaaaaa_excluded : Excluded (pack [140] [98] [84, 98, 140, 161, 266, 273] [98] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector0placement0aaaaabaaaaaa_excluded sector0placement0aaaaabaaaaab_excluded

private theorem sector0placement0aaaaabaaaabaaa_excluded : Excluded (pack [140] [98] [140] [273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 0 (.split 5 1 (.split 4 4 (.split 4 8 (.split 5 5 (.split 5 6 (.split 4 1 (.split 5 0 (.double 8 11 16 17 16 17 11) (.double 5 13 15 10 16 10 12)) (.split 5 0 (.double 5 9 14 12 16 10 12) (.double 5 9 13 12 16 10 16))) (.double 6 13 14 17 14 17 13)) (.double 5 12 16 17 16 17 12)) (.double 5 10 16 17 16 17 10)) (.double 7 9 15 17 15 17 9)) (.double 7 11 15 17 15 17 11)) (.double 6 8 14 17 14 17 8)) (by decide +kernel)

private theorem sector0placement0aaaaabaaaabaabaa_excluded : Excluded (pack [140] [98] [98, 266] [273] [84, 98, 266, 273] [98, 140, 161, 266]) :=
  verify_sound (cert := .split 2 3 (.split 4 2 (.split 4 3 (.split 5 0 (.split 5 8 (.split 4 0 (.split 5 1 (.double 5 13 14 10 15 10 12) (.double 8 11 15 17 15 17 11)) (.split 5 1 (.double 5 9 13 12 15 10 15) (.double 5 9 16 12 15 10 12))) (.double 6 13 16 17 16 17 13)) (.double 7 11 14 17 14 17 11)) (.double 7 9 14 17 14 17 9)) (.double 6 8 16 17 16 17 8)) (.split 4 0 (.split 4 5 (.split 5 2 (.split 5 6 (.split 4 1 (.split 5 0 (.double 5 9 14 12 15 10 12) (.double 5 9 13 12 15 10 15)) (.split 5 0 (.double 8 11 15 17 15 17 11) (.double 5 13 16 10 15 10 12))) (.double 6 13 14 17 14 17 13)) (.double 7 11 16 17 16 17 11)) (.double 7 9 16 17 16 17 9)) (.double 6 8 14 17 14 17 8))) (by decide +kernel)

private theorem sector0placement0aaaaabaaaabaabab_excluded : Excluded (pack [140] [98] [98, 266] [273] [84, 98, 266, 273] [84, 273]) :=
  verify_sound (cert := .double 5 12 15 17 15 17 12) (by decide +kernel)

private theorem sector0placement0aaaaabaaaabaaba_excluded : Excluded (pack [140] [98] [98, 266] [273] [84, 98, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 4 sector0placement0aaaaabaaaabaabaa_excluded sector0placement0aaaaabaaaabaabab_excluded

private theorem sector0placement0aaaaabaaaabaabb_excluded : Excluded (pack [140] [98] [98, 266] [273] [140, 161] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 10 15 17 15 17 10) (by decide +kernel)

private theorem sector0placement0aaaaabaaaabaab_excluded : Excluded (pack [140] [98] [98, 266] [273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 7 sector0placement0aaaaabaaaabaaba_excluded sector0placement0aaaaabaaaabaabb_excluded

private theorem sector0placement0aaaaabaaaabaa_excluded : Excluded (pack [140] [98] [98, 140, 266] [273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 1 sector0placement0aaaaabaaaabaaa_excluded sector0placement0aaaaabaaaabaab_excluded

private theorem sector0placement0aaaaabaaaabab_excluded : Excluded (pack [140] [98] [84] [273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 1 (.split 5 0 (.split 4 3 (.split 4 8 (.split 5 5 (.split 5 7 (.split 4 0 (.split 5 1 (.double 8 11 16 17 16 17 11) (.double 5 13 14 10 16 10 12)) (.split 5 1 (.double 5 9 15 12 16 10 12) (.double 5 9 13 12 16 10 16))) (.double 6 13 15 17 15 17 13)) (.double 5 12 16 17 16 17 12)) (.double 5 10 16 17 16 17 10)) (.double 7 9 14 17 14 17 9)) (.double 7 11 14 17 14 17 11)) (.double 6 8 15 17 15 17 8)) (by decide +kernel)

private theorem sector0placement0aaaaabaaaaba_excluded : Excluded (pack [140] [98] [84, 98, 140, 266] [273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 4 sector0placement0aaaaabaaaabaa_excluded sector0placement0aaaaabaaaabab_excluded

private theorem sector0placement0aaaaabaaaabbaa_excluded : Excluded (pack [140] [98] [161, 273] [273] [140, 161, 266, 273] [84, 98, 161, 273]) :=
  verify_sound (cert := .split 2 4 (.split 4 2 (.split 4 4 (.split 5 1 (.split 5 8 (.split 4 0 (.split 5 0 (.double 5 9 13 12 14 10 14) (.double 5 9 16 12 14 10 12)) (.split 5 0 (.double 5 13 15 10 14 10 12) (.double 8 11 14 17 14 17 11))) (.double 6 13 16 17 16 17 13)) (.double 7 11 15 17 15 17 11)) (.double 7 9 15 17 15 17 9)) (.double 6 8 16 17 16 17 8)) (.split 4 1 (.split 4 5 (.split 5 2 (.split 5 7 (.split 4 0 (.split 5 0 (.double 5 9 13 12 14 10 14) (.double 5 9 15 12 14 10 12)) (.split 5 0 (.double 5 13 16 10 14 10 12) (.double 8 11 14 17 14 17 11))) (.double 6 13 15 17 15 17 13)) (.double 7 11 16 17 16 17 11)) (.double 7 9 16 17 16 17 9)) (.double 6 8 15 17 15 17 8))) (by decide +kernel)

private theorem sector0placement0aaaaabaaaabbab_excluded : Excluded (pack [140] [98] [161, 273] [273] [140, 161, 266, 273] [140, 266]) :=
  verify_sound (cert := .double 5 12 14 17 14 17 12) (by decide +kernel)

private theorem sector0placement0aaaaabaaaabba_excluded : Excluded (pack [140] [98] [161, 273] [273] [140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 3 sector0placement0aaaaabaaaabbaa_excluded sector0placement0aaaaabaaaabbab_excluded

private theorem sector0placement0aaaaabaaaabbb_excluded : Excluded (pack [140] [98] [161, 273] [273] [84, 98] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 10 14 17 14 17 10) (by decide +kernel)

private theorem sector0placement0aaaaabaaaabb_excluded : Excluded (pack [140] [98] [161, 273] [273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 6 sector0placement0aaaaabaaaabba_excluded sector0placement0aaaaabaaaabbb_excluded

private theorem sector0placement0aaaaabaaaab_excluded : Excluded (pack [140] [98] [84, 98, 140, 161, 266, 273] [273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector0placement0aaaaabaaaaba_excluded sector0placement0aaaaabaaaabb_excluded

private theorem sector0placement0aaaaabaaaa_excluded : Excluded (pack [140] [98] [84, 98, 140, 161, 266, 273] [98, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 0 sector0placement0aaaaabaaaaa_excluded sector0placement0aaaaabaaaab_excluded

private theorem sector0placement0aaaaabaaab_excluded : Excluded (pack [140] [98] [84, 98, 140, 161, 266, 273] [266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 7 9 11 17 11 17 9) (by decide +kernel)

private theorem sector0placement0aaaaabaaa_excluded : Excluded (pack [140] [98] [84, 98, 140, 161, 266, 273] [98, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 3 sector0placement0aaaaabaaaa_excluded sector0placement0aaaaabaaab_excluded

private theorem sector0placement0aaaaabaab_excluded : Excluded (pack [140] [98] [84, 98, 140, 161, 266, 273] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 6 8 13 17 13 17 8) (by decide +kernel)

private theorem sector0placement0aaaaabaa_excluded : Excluded (pack [140] [98] [84, 98, 140, 161, 266, 273] [84, 98, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 2 sector0placement0aaaaabaaa_excluded sector0placement0aaaaabaab_excluded

private theorem sector0placement0aaaaababaaaaaa_excluded : Excluded (pack [140] [266] [140] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 0 (.split 5 0 (.split 4 4 (.split 4 8 (.split 5 5 (.split 5 7 (.split 4 1 (.split 5 1 (.double 5 11 15 10 16 10 12) (.double 8 13 16 17 16 17 13)) (.split 5 1 (.double 5 9 11 12 16 10 16) (.double 5 9 14 12 16 10 12))) (.double 7 13 15 17 15 17 13)) (.double 5 12 16 17 16 17 12)) (.double 5 10 16 17 16 17 10)) (.double 7 9 15 17 15 17 9)) (.double 6 11 14 17 14 17 11)) (.double 6 8 14 17 14 17 8)) (by decide +kernel)

private theorem sector0placement0aaaaababaaaaabaa_excluded : Excluded (pack [140] [266] [98, 266] [84] [84, 98, 266, 273] [98, 140, 161, 266]) :=
  verify_sound (cert := .split 2 3 (.split 4 2 (.split 4 3 (.split 5 2 (.split 5 6 (.split 4 0 (.split 5 0 (.double 5 11 14 10 15 10 12) (.double 8 13 15 17 15 17 13)) (.split 5 0 (.double 5 9 11 12 15 10 15) (.double 5 9 16 12 15 10 12))) (.double 7 13 14 17 14 17 13)) (.double 6 11 16 17 16 17 11)) (.double 7 9 14 17 14 17 9)) (.double 6 8 16 17 16 17 8)) (.split 4 0 (.split 4 5 (.split 5 0 (.split 5 8 (.split 4 1 (.split 5 1 (.double 5 9 14 12 15 10 12) (.double 5 9 11 12 15 10 15)) (.split 5 1 (.double 8 13 15 17 15 17 13) (.double 5 11 16 10 15 10 12))) (.double 7 13 16 17 16 17 13)) (.double 6 11 14 17 14 17 11)) (.double 7 9 16 17 16 17 9)) (.double 6 8 14 17 14 17 8))) (by decide +kernel)

private theorem sector0placement0aaaaababaaaaabab_excluded : Excluded (pack [140] [266] [98, 266] [84] [84, 98, 266, 273] [84, 273]) :=
  verify_sound (cert := .double 5 12 15 17 15 17 12) (by decide +kernel)

private theorem sector0placement0aaaaababaaaaaba_excluded : Excluded (pack [140] [266] [98, 266] [84] [84, 98, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 4 sector0placement0aaaaababaaaaabaa_excluded sector0placement0aaaaababaaaaabab_excluded

private theorem sector0placement0aaaaababaaaaabb_excluded : Excluded (pack [140] [266] [98, 266] [84] [140, 161] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 10 15 17 15 17 10) (by decide +kernel)

private theorem sector0placement0aaaaababaaaaab_excluded : Excluded (pack [140] [266] [98, 266] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 7 sector0placement0aaaaababaaaaaba_excluded sector0placement0aaaaababaaaaabb_excluded

private theorem sector0placement0aaaaababaaaaa_excluded : Excluded (pack [140] [266] [98, 140, 266] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 1 sector0placement0aaaaababaaaaaa_excluded sector0placement0aaaaababaaaaab_excluded

private theorem sector0placement0aaaaababaaaab_excluded : Excluded (pack [140] [266] [84] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 1 (.split 5 1 (.split 4 3 (.split 4 8 (.split 5 5 (.split 5 6 (.split 4 0 (.split 5 0 (.double 5 11 14 10 16 10 12) (.double 8 13 16 17 16 17 13)) (.split 5 0 (.double 5 9 11 12 16 10 16) (.double 5 9 15 12 16 10 12))) (.double 7 13 14 17 14 17 13)) (.double 5 12 16 17 16 17 12)) (.double 5 10 16 17 16 17 10)) (.double 7 9 14 17 14 17 9)) (.double 6 11 15 17 15 17 11)) (.double 6 8 15 17 15 17 8)) (by decide +kernel)

private theorem sector0placement0aaaaababaaaa_excluded : Excluded (pack [140] [266] [84, 98, 140, 266] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 4 sector0placement0aaaaababaaaaa_excluded sector0placement0aaaaababaaaab_excluded

private theorem sector0placement0aaaaababaaabaa_excluded : Excluded (pack [140] [266] [161, 273] [84] [140, 161, 266, 273] [84, 98, 161, 273]) :=
  verify_sound (cert := .split 2 4 (.split 4 2 (.split 4 4 (.split 5 2 (.split 5 7 (.split 4 0 (.split 5 0 (.double 5 9 16 12 14 10 12) (.double 5 9 11 12 14 10 14)) (.split 5 0 (.double 8 13 14 17 14 17 13) (.double 5 11 15 10 14 10 12))) (.double 7 13 15 17 15 17 13)) (.double 6 11 16 17 16 17 11)) (.double 7 9 15 17 15 17 9)) (.double 6 8 16 17 16 17 8)) (.split 4 1 (.split 4 5 (.split 5 1 (.split 5 8 (.split 4 0 (.split 5 0 (.double 5 9 15 12 14 10 12) (.double 5 9 11 12 14 10 14)) (.split 5 0 (.double 8 13 14 17 14 17 13) (.double 5 11 16 10 14 10 12))) (.double 7 13 16 17 16 17 13)) (.double 6 11 15 17 15 17 11)) (.double 7 9 16 17 16 17 9)) (.double 6 8 15 17 15 17 8))) (by decide +kernel)

private theorem sector0placement0aaaaababaaabab_excluded : Excluded (pack [140] [266] [161, 273] [84] [140, 161, 266, 273] [140, 266]) :=
  verify_sound (cert := .double 5 12 14 17 14 17 12) (by decide +kernel)

private theorem sector0placement0aaaaababaaaba_excluded : Excluded (pack [140] [266] [161, 273] [84] [140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 3 sector0placement0aaaaababaaabaa_excluded sector0placement0aaaaababaaabab_excluded

private theorem sector0placement0aaaaababaaabb_excluded : Excluded (pack [140] [266] [161, 273] [84] [84, 98] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 10 14 17 14 17 10) (by decide +kernel)

private theorem sector0placement0aaaaababaaab_excluded : Excluded (pack [140] [266] [161, 273] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 6 sector0placement0aaaaababaaaba_excluded sector0placement0aaaaababaaabb_excluded

private theorem sector0placement0aaaaababaaa_excluded : Excluded (pack [140] [266] [84, 98, 140, 161, 266, 273] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector0placement0aaaaababaaaa_excluded sector0placement0aaaaababaaab_excluded

private theorem sector0placement0aaaaababaabaaa_excluded : Excluded (pack [140] [266] [140] [266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 0 (.split 5 0 (.split 4 4 (.split 4 8 (.split 5 5 (.split 5 7 (.split 4 1 (.split 5 1 (.double 5 8 15 12 16 10 12) (.double 5 8 13 12 16 10 16)) (.split 5 1 (.double 8 12 15 17 15 17 12) (.double 5 13 14 10 16 10 12))) (.double 7 13 15 17 15 17 13)) (.double 5 12 16 17 16 17 12)) (.double 5 10 16 17 16 17 10)) (.double 7 9 15 17 15 17 9)) (.double 6 11 14 17 14 17 11)) (.double 6 8 14 17 14 17 8)) (by decide +kernel)

private theorem sector0placement0aaaaababaabaabaa_excluded : Excluded (pack [140] [266] [98, 266] [266] [84, 98, 266, 273] [98, 140, 161, 266]) :=
  verify_sound (cert := .split 2 3 (.split 4 2 (.split 4 3 (.split 5 2 (.split 5 6 (.split 4 0 (.split 5 0 (.double 5 8 14 12 15 10 12) (.double 5 8 13 12 15 10 15)) (.split 5 0 (.double 8 12 14 17 14 17 12) (.double 5 13 16 10 15 10 12))) (.double 7 13 14 17 14 17 13)) (.double 6 11 16 17 16 17 11)) (.double 7 9 14 17 14 17 9)) (.double 6 8 16 17 16 17 8)) (.split 4 0 (.split 4 5 (.split 5 0 (.split 5 8 (.split 4 1 (.split 5 1 (.double 5 13 14 10 15 10 12) (.double 8 12 16 17 16 17 12)) (.split 5 1 (.double 5 8 13 12 15 10 15) (.double 5 8 16 12 15 10 12))) (.double 7 13 16 17 16 17 13)) (.double 6 11 14 17 14 17 11)) (.double 7 9 16 17 16 17 9)) (.double 6 8 14 17 14 17 8))) (by decide +kernel)

private theorem sector0placement0aaaaababaabaabab_excluded : Excluded (pack [140] [266] [98, 266] [266] [84, 98, 266, 273] [84, 273]) :=
  verify_sound (cert := .double 5 12 15 17 15 17 12) (by decide +kernel)

private theorem sector0placement0aaaaababaabaaba_excluded : Excluded (pack [140] [266] [98, 266] [266] [84, 98, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 4 sector0placement0aaaaababaabaabaa_excluded sector0placement0aaaaababaabaabab_excluded

private theorem sector0placement0aaaaababaabaabb_excluded : Excluded (pack [140] [266] [98, 266] [266] [140, 161] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 10 15 17 15 17 10) (by decide +kernel)

private theorem sector0placement0aaaaababaabaab_excluded : Excluded (pack [140] [266] [98, 266] [266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 7 sector0placement0aaaaababaabaaba_excluded sector0placement0aaaaababaabaabb_excluded

private theorem sector0placement0aaaaababaabaa_excluded : Excluded (pack [140] [266] [98, 140, 266] [266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 1 sector0placement0aaaaababaabaaa_excluded sector0placement0aaaaababaabaab_excluded

private theorem sector0placement0aaaaababaabab_excluded : Excluded (pack [140] [266] [84] [266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 1 (.split 5 1 (.split 4 3 (.split 4 8 (.split 5 5 (.split 5 6 (.split 4 0 (.split 5 0 (.double 5 8 14 12 16 10 12) (.double 5 8 13 12 16 10 16)) (.split 5 0 (.double 8 12 14 17 14 17 12) (.double 5 13 15 10 16 10 12))) (.double 7 13 14 17 14 17 13)) (.double 5 12 16 17 16 17 12)) (.double 5 10 16 17 16 17 10)) (.double 7 9 14 17 14 17 9)) (.double 6 11 15 17 15 17 11)) (.double 6 8 15 17 15 17 8)) (by decide +kernel)

private theorem sector0placement0aaaaababaaba_excluded : Excluded (pack [140] [266] [84, 98, 140, 266] [266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 4 sector0placement0aaaaababaabaa_excluded sector0placement0aaaaababaabab_excluded

private theorem sector0placement0aaaaababaabbaa_excluded : Excluded (pack [140] [266] [161, 273] [266] [140, 161, 266, 273] [84, 98, 161, 273]) :=
  verify_sound (cert := .split 2 4 (.split 4 2 (.split 4 4 (.split 5 2 (.split 5 7 (.split 4 0 (.split 5 0 (.double 5 13 16 10 14 10 12) (.double 8 12 15 17 15 17 12)) (.split 5 0 (.double 5 8 13 12 14 10 14) (.double 5 8 15 12 14 10 12))) (.double 7 13 15 17 15 17 13)) (.double 6 11 16 17 16 17 11)) (.double 7 9 15 17 15 17 9)) (.double 6 8 16 17 16 17 8)) (.split 4 1 (.split 4 5 (.split 5 1 (.split 5 8 (.split 4 0 (.split 5 0 (.double 5 13 15 10 14 10 12) (.double 8 12 16 17 16 17 12)) (.split 5 0 (.double 5 8 13 12 14 10 14) (.double 5 8 16 12 14 10 12))) (.double 7 13 16 17 16 17 13)) (.double 6 11 15 17 15 17 11)) (.double 7 9 16 17 16 17 9)) (.double 6 8 15 17 15 17 8))) (by decide +kernel)

private theorem sector0placement0aaaaababaabbab_excluded : Excluded (pack [140] [266] [161, 273] [266] [140, 161, 266, 273] [140, 266]) :=
  verify_sound (cert := .double 5 12 14 17 14 17 12) (by decide +kernel)

private theorem sector0placement0aaaaababaabba_excluded : Excluded (pack [140] [266] [161, 273] [266] [140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 3 sector0placement0aaaaababaabbaa_excluded sector0placement0aaaaababaabbab_excluded

private theorem sector0placement0aaaaababaabbb_excluded : Excluded (pack [140] [266] [161, 273] [266] [84, 98] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 10 14 17 14 17 10) (by decide +kernel)

private theorem sector0placement0aaaaababaabb_excluded : Excluded (pack [140] [266] [161, 273] [266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 6 sector0placement0aaaaababaabba_excluded sector0placement0aaaaababaabbb_excluded

private theorem sector0placement0aaaaababaab_excluded : Excluded (pack [140] [266] [84, 98, 140, 161, 266, 273] [266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector0placement0aaaaababaaba_excluded sector0placement0aaaaababaabb_excluded

private theorem sector0placement0aaaaababaa_excluded : Excluded (pack [140] [266] [84, 98, 140, 161, 266, 273] [84, 266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 1 sector0placement0aaaaababaaa_excluded sector0placement0aaaaababaab_excluded

private theorem sector0placement0aaaaababab_excluded : Excluded (pack [140] [266] [84, 98, 140, 161, 266, 273] [98] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 7 9 13 17 13 17 9) (by decide +kernel)

private theorem sector0placement0aaaaababa_excluded : Excluded (pack [140] [266] [84, 98, 140, 161, 266, 273] [84, 98, 266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 5 sector0placement0aaaaababaa_excluded sector0placement0aaaaababab_excluded

private theorem sector0placement0aaaaababb_excluded : Excluded (pack [140] [266] [84, 98, 140, 161, 266, 273] [273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 6 8 11 17 11 17 8) (by decide +kernel)

private theorem sector0placement0aaaaabab_excluded : Excluded (pack [140] [266] [84, 98, 140, 161, 266, 273] [84, 98, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 0 sector0placement0aaaaababa_excluded sector0placement0aaaaababb_excluded

private theorem sector0placement0aaaaaba_excluded : Excluded (pack [140] [98, 266] [84, 98, 140, 161, 266, 273] [84, 98, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 1 3 sector0placement0aaaaabaa_excluded sector0placement0aaaaabab_excluded

private theorem sector0placement0aaaaabb_excluded : Excluded (pack [140] [98, 266] [84, 98, 140, 161, 266, 273] [140, 161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 10 12 17 12 17 10) (by decide +kernel)

private theorem sector0placement0aaaaab_excluded : Excluded (pack [140] [98, 266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 7 sector0placement0aaaaaba_excluded sector0placement0aaaaabb_excluded

private theorem sector0placement0aaaaa_excluded : Excluded (pack [140] [98, 140, 266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 1 1 sector0placement0aaaaaa_excluded sector0placement0aaaaab_excluded

private theorem sector0placement0aaaabaaaaaaa_excluded : Excluded (pack [140] [84] [140] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 0 (.split 5 1 (.split 4 4 (.split 4 8 (.split 5 3 (.split 5 8 (.split 4 1 (.split 5 0 (.double 5 8 11 13 16 10 16) (.double 5 8 15 13 16 10 13)) (.split 5 0 (.double 5 11 14 10 16 10 13) (.double 8 13 15 17 15 17 13))) (.double 5 13 16 17 16 17 13)) (.double 6 12 14 17 14 17 12)) (.double 5 10 16 17 16 17 10)) (.double 7 9 15 17 15 17 9)) (.double 7 11 15 17 15 17 11)) (.double 6 8 14 17 14 17 8)) (by decide +kernel)

private theorem sector0placement0aaaabaaaaaabaa_excluded : Excluded (pack [140] [84] [98, 266] [84] [84, 98, 266, 273] [84, 98, 266, 273]) :=
  verify_sound (cert := .split 2 3 (.split 4 2 (.split 4 3 (.split 5 0 (.split 5 5 (.split 4 0 (.split 5 1 (.double 5 8 14 13 15 10 13) (.double 5 8 11 13 15 10 15)) (.split 5 1 (.double 8 13 14 17 14 17 13) (.double 5 11 16 10 15 10 13))) (.double 6 12 16 17 16 17 12)) (.double 7 11 14 17 14 17 11)) (.double 7 9 14 17 14 17 9)) (.double 6 8 16 17 16 17 8)) (.split 4 0 (.split 4 5 (.split 5 2 (.split 5 3 (.split 4 1 (.split 5 0 (.double 5 11 14 10 15 10 13) (.double 8 13 16 17 16 17 13)) (.split 5 0 (.double 5 8 11 13 15 10 15) (.double 5 8 16 13 15 10 13))) (.double 6 12 14 17 14 17 12)) (.double 7 11 16 17 16 17 11)) (.double 7 9 16 17 16 17 9)) (.double 6 8 14 17 14 17 8))) (by decide +kernel)

private theorem sector0placement0aaaabaaaaaabab_excluded : Excluded (pack [140] [84] [98, 266] [84] [84, 98, 266, 273] [140, 161]) :=
  verify_sound (cert := .double 5 13 15 17 15 17 13) (by decide +kernel)

private theorem sector0placement0aaaabaaaaaaba_excluded : Excluded (pack [140] [84] [98, 266] [84] [84, 98, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 7 sector0placement0aaaabaaaaaabaa_excluded sector0placement0aaaabaaaaaabab_excluded

private theorem sector0placement0aaaabaaaaaabb_excluded : Excluded (pack [140] [84] [98, 266] [84] [140, 161] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 10 15 17 15 17 10) (by decide +kernel)

private theorem sector0placement0aaaabaaaaaab_excluded : Excluded (pack [140] [84] [98, 266] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 7 sector0placement0aaaabaaaaaaba_excluded sector0placement0aaaabaaaaaabb_excluded

private theorem sector0placement0aaaabaaaaaa_excluded : Excluded (pack [140] [84] [98, 140, 266] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 1 sector0placement0aaaabaaaaaaa_excluded sector0placement0aaaabaaaaaab_excluded

private theorem sector0placement0aaaabaaaaab_excluded : Excluded (pack [140] [84] [84] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 1 (.split 5 0 (.split 4 3 (.split 4 8 (.split 5 4 (.split 5 8 (.split 4 0 (.split 5 1 (.double 5 8 11 13 16 10 16) (.double 5 8 14 13 16 10 13)) (.split 5 1 (.double 5 11 15 10 16 10 13) (.double 8 13 14 17 14 17 13))) (.double 5 13 16 17 16 17 13)) (.double 6 12 15 17 15 17 12)) (.double 5 10 16 17 16 17 10)) (.double 7 9 14 17 14 17 9)) (.double 7 11 14 17 14 17 11)) (.double 6 8 15 17 15 17 8)) (by decide +kernel)

private theorem sector0placement0aaaabaaaaa_excluded : Excluded (pack [140] [84] [84, 98, 140, 266] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 4 sector0placement0aaaabaaaaaa_excluded sector0placement0aaaabaaaaab_excluded

private theorem sector0placement0aaaabaaaabaa_excluded : Excluded (pack [140] [84] [161, 273] [84] [140, 161, 266, 273] [140, 161, 266, 273]) :=
  verify_sound (cert := .split 2 4 (.split 4 2 (.split 4 4 (.split 5 1 (.split 5 5 (.split 4 0 (.split 5 0 (.double 8 13 15 17 15 17 13) (.double 5 11 16 10 14 10 13)) (.split 5 0 (.double 5 8 15 13 14 10 13) (.double 5 8 11 13 14 10 14))) (.double 6 12 16 17 16 17 12)) (.double 7 11 15 17 15 17 11)) (.double 7 9 15 17 15 17 9)) (.double 6 8 16 17 16 17 8)) (.split 4 1 (.split 4 5 (.split 5 2 (.split 5 4 (.split 4 0 (.split 5 0 (.double 8 13 16 17 16 17 13) (.double 5 11 15 10 14 10 13)) (.split 5 0 (.double 5 8 16 13 14 10 13) (.double 5 8 11 13 14 10 14))) (.double 6 12 15 17 15 17 12)) (.double 7 11 16 17 16 17 11)) (.double 7 9 16 17 16 17 9)) (.double 6 8 15 17 15 17 8))) (by decide +kernel)

private theorem sector0placement0aaaabaaaabab_excluded : Excluded (pack [140] [84] [161, 273] [84] [140, 161, 266, 273] [84, 98]) :=
  verify_sound (cert := .double 5 13 14 17 14 17 13) (by decide +kernel)

private theorem sector0placement0aaaabaaaaba_excluded : Excluded (pack [140] [84] [161, 273] [84] [140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 6 sector0placement0aaaabaaaabaa_excluded sector0placement0aaaabaaaabab_excluded

private theorem sector0placement0aaaabaaaabb_excluded : Excluded (pack [140] [84] [161, 273] [84] [84, 98] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 10 14 17 14 17 10) (by decide +kernel)

private theorem sector0placement0aaaabaaaab_excluded : Excluded (pack [140] [84] [161, 273] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 6 sector0placement0aaaabaaaaba_excluded sector0placement0aaaabaaaabb_excluded

private theorem sector0placement0aaaabaaaa_excluded : Excluded (pack [140] [84] [84, 98, 140, 161, 266, 273] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector0placement0aaaabaaaaa_excluded sector0placement0aaaabaaaab_excluded

private theorem sector0placement0aaaabaaabaaa_excluded : Excluded (pack [140] [84] [140] [161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 0 (.split 5 1 (.split 4 4 (.split 4 8 (.split 5 3 (.split 5 8 (.split 4 1 (.split 5 0 (.double 8 11 16 17 16 17 11) (.double 5 12 15 10 16 10 13)) (.split 5 0 (.double 5 9 14 13 16 10 13) (.double 5 9 12 13 16 10 16))) (.double 5 13 16 17 16 17 13)) (.double 6 12 14 17 14 17 12)) (.double 5 10 16 17 16 17 10)) (.double 7 9 15 17 15 17 9)) (.double 7 11 15 17 15 17 11)) (.double 6 8 14 17 14 17 8)) (by decide +kernel)

private theorem sector0placement0aaaabaaabaabaa_excluded : Excluded (pack [140] [84] [98, 266] [161] [84, 98, 266, 273] [84, 98, 266, 273]) :=
  verify_sound (cert := .split 2 3 (.split 4 2 (.split 4 3 (.split 5 0 (.split 5 5 (.split 4 0 (.split 5 1 (.double 5 12 14 10 15 10 13) (.double 8 11 15 17 15 17 11)) (.split 5 1 (.double 5 9 12 13 15 10 15) (.double 5 9 16 13 15 10 13))) (.double 6 12 16 17 16 17 12)) (.double 7 11 14 17 14 17 11)) (.double 7 9 14 17 14 17 9)) (.double 6 8 16 17 16 17 8)) (.split 4 0 (.split 4 5 (.split 5 2 (.split 5 3 (.split 4 1 (.split 5 0 (.double 5 9 14 13 15 10 13) (.double 5 9 12 13 15 10 15)) (.split 5 0 (.double 8 11 15 17 15 17 11) (.double 5 12 16 10 15 10 13))) (.double 6 12 14 17 14 17 12)) (.double 7 11 16 17 16 17 11)) (.double 7 9 16 17 16 17 9)) (.double 6 8 14 17 14 17 8))) (by decide +kernel)

private theorem sector0placement0aaaabaaabaabab_excluded : Excluded (pack [140] [84] [98, 266] [161] [84, 98, 266, 273] [140, 161]) :=
  verify_sound (cert := .double 5 13 15 17 15 17 13) (by decide +kernel)

private theorem sector0placement0aaaabaaabaaba_excluded : Excluded (pack [140] [84] [98, 266] [161] [84, 98, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 7 sector0placement0aaaabaaabaabaa_excluded sector0placement0aaaabaaabaabab_excluded

private theorem sector0placement0aaaabaaabaabb_excluded : Excluded (pack [140] [84] [98, 266] [161] [140, 161] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 10 15 17 15 17 10) (by decide +kernel)

private theorem sector0placement0aaaabaaabaab_excluded : Excluded (pack [140] [84] [98, 266] [161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 7 sector0placement0aaaabaaabaaba_excluded sector0placement0aaaabaaabaabb_excluded

private theorem sector0placement0aaaabaaabaa_excluded : Excluded (pack [140] [84] [98, 140, 266] [161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 1 sector0placement0aaaabaaabaaa_excluded sector0placement0aaaabaaabaab_excluded

private theorem sector0placement0aaaabaaabab_excluded : Excluded (pack [140] [84] [84] [161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 1 (.split 5 0 (.split 4 3 (.split 4 8 (.split 5 4 (.split 5 8 (.split 4 0 (.split 5 1 (.double 8 11 16 17 16 17 11) (.double 5 12 14 10 16 10 13)) (.split 5 1 (.double 5 9 15 13 16 10 13) (.double 5 9 12 13 16 10 16))) (.double 5 13 16 17 16 17 13)) (.double 6 12 15 17 15 17 12)) (.double 5 10 16 17 16 17 10)) (.double 7 9 14 17 14 17 9)) (.double 7 11 14 17 14 17 11)) (.double 6 8 15 17 15 17 8)) (by decide +kernel)

private theorem sector0placement0aaaabaaaba_excluded : Excluded (pack [140] [84] [84, 98, 140, 266] [161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 4 sector0placement0aaaabaaabaa_excluded sector0placement0aaaabaaabab_excluded

private theorem sector0placement0aaaabaaabbaa_excluded : Excluded (pack [140] [84] [161, 273] [161] [140, 161, 266, 273] [140, 161, 266, 273]) :=
  verify_sound (cert := .split 2 4 (.split 4 2 (.split 4 4 (.split 5 1 (.split 5 5 (.split 4 0 (.split 5 0 (.double 5 9 12 13 14 10 14) (.double 5 9 16 13 14 10 13)) (.split 5 0 (.double 5 12 15 10 14 10 13) (.double 8 11 14 17 14 17 11))) (.double 6 12 16 17 16 17 12)) (.double 7 11 15 17 15 17 11)) (.double 7 9 15 17 15 17 9)) (.double 6 8 16 17 16 17 8)) (.split 4 1 (.split 4 5 (.split 5 2 (.split 5 4 (.split 4 0 (.split 5 0 (.double 5 9 12 13 14 10 14) (.double 5 9 15 13 14 10 13)) (.split 5 0 (.double 5 12 16 10 14 10 13) (.double 8 11 14 17 14 17 11))) (.double 6 12 15 17 15 17 12)) (.double 7 11 16 17 16 17 11)) (.double 7 9 16 17 16 17 9)) (.double 6 8 15 17 15 17 8))) (by decide +kernel)

private theorem sector0placement0aaaabaaabbab_excluded : Excluded (pack [140] [84] [161, 273] [161] [140, 161, 266, 273] [84, 98]) :=
  verify_sound (cert := .double 5 13 14 17 14 17 13) (by decide +kernel)

private theorem sector0placement0aaaabaaabba_excluded : Excluded (pack [140] [84] [161, 273] [161] [140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 6 sector0placement0aaaabaaabbaa_excluded sector0placement0aaaabaaabbab_excluded

private theorem sector0placement0aaaabaaabbb_excluded : Excluded (pack [140] [84] [161, 273] [161] [84, 98] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 10 14 17 14 17 10) (by decide +kernel)

private theorem sector0placement0aaaabaaabb_excluded : Excluded (pack [140] [84] [161, 273] [161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 6 sector0placement0aaaabaaabba_excluded sector0placement0aaaabaaabbb_excluded

private theorem sector0placement0aaaabaaab_excluded : Excluded (pack [140] [84] [84, 98, 140, 161, 266, 273] [161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector0placement0aaaabaaaba_excluded sector0placement0aaaabaaabb_excluded

private theorem sector0placement0aaaabaaa_excluded : Excluded (pack [140] [84] [84, 98, 140, 161, 266, 273] [84, 161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 0 sector0placement0aaaabaaaa_excluded sector0placement0aaaabaaab_excluded

private theorem sector0placement0aaaabaab_excluded : Excluded (pack [140] [84] [84, 98, 140, 161, 266, 273] [273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 10 13 17 13 17 10) (by decide +kernel)

private theorem sector0placement0aaaabaa_excluded : Excluded (pack [140] [84] [84, 98, 140, 161, 266, 273] [84, 161, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 8 sector0placement0aaaabaaa_excluded sector0placement0aaaabaab_excluded

private theorem sector0placement0aaaabab_excluded : Excluded (pack [140] [84] [84, 98, 140, 161, 266, 273] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 7 9 11 17 11 17 9) (by decide +kernel)

private theorem sector0placement0aaaaba_excluded : Excluded (pack [140] [84] [84, 98, 140, 161, 266, 273] [84, 140, 161, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 3 sector0placement0aaaabaa_excluded sector0placement0aaaabab_excluded

private theorem sector0placement0aaaabb_excluded : Excluded (pack [140] [84] [84, 98, 140, 161, 266, 273] [98, 266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 6 8 12 17 12 17 8) (by decide +kernel)

private theorem sector0placement0aaaab_excluded : Excluded (pack [140] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 1 sector0placement0aaaaba_excluded sector0placement0aaaabb_excluded

private theorem sector0placement0aaaa_excluded : Excluded (pack [140] [84, 98, 140, 266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 1 4 sector0placement0aaaaa_excluded sector0placement0aaaab_excluded

private theorem sector0placement0aaabaaaaaaaa_excluded : Excluded (pack [140] [161] [140] [266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 0 (.split 5 2 (.split 4 4 (.split 4 8 (.split 5 4 (.split 5 6 (.split 4 1 (.split 5 0 (.double 5 13 15 10 16 10 11) (.double 8 12 16 17 16 17 12)) (.split 5 0 (.double 5 9 13 11 16 10 16) (.double 5 9 14 11 16 10 11))) (.double 6 13 14 17 14 17 13)) (.double 7 12 15 17 15 17 12)) (.double 5 10 16 17 16 17 10)) (.double 7 9 15 17 15 17 9)) (.double 5 11 16 17 16 17 11)) (.double 6 8 14 17 14 17 8)) (by decide +kernel)

private theorem sector0placement0aaabaaaaaaabaa_excluded : Excluded (pack [140] [161] [98, 266] [266] [84, 98, 266, 273] [84, 140, 161, 273]) :=
  verify_sound (cert := .split 2 3 (.split 4 2 (.split 4 3 (.split 5 3 (.split 5 8 (.split 4 0 (.split 5 0 (.double 8 12 15 17 15 17 12) (.double 5 13 14 10 15 10 11)) (.split 5 0 (.double 5 9 16 11 15 10 11) (.double 5 9 13 11 15 10 15))) (.double 6 13 16 17 16 17 13)) (.double 7 12 14 17 14 17 12)) (.double 7 9 14 17 14 17 9)) (.double 6 8 16 17 16 17 8)) (.split 4 0 (.split 4 5 (.split 5 5 (.split 5 6 (.split 4 1 (.split 5 0 (.double 5 9 13 11 15 10 15) (.double 5 9 14 11 15 10 11)) (.split 5 0 (.double 5 13 16 10 15 10 11) (.double 8 12 15 17 15 17 12))) (.double 6 13 14 17 14 17 13)) (.double 7 12 16 17 16 17 12)) (.double 7 9 16 17 16 17 9)) (.double 6 8 14 17 14 17 8))) (by decide +kernel)

private theorem sector0placement0aaabaaaaaaabab_excluded : Excluded (pack [140] [161] [98, 266] [266] [84, 98, 266, 273] [98, 266]) :=
  verify_sound (cert := .double 5 11 15 17 15 17 11) (by decide +kernel)

private theorem sector0placement0aaabaaaaaaaba_excluded : Excluded (pack [140] [161] [98, 266] [266] [84, 98, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 1 sector0placement0aaabaaaaaaabaa_excluded sector0placement0aaabaaaaaaabab_excluded

private theorem sector0placement0aaabaaaaaaabb_excluded : Excluded (pack [140] [161] [98, 266] [266] [140, 161] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 10 15 17 15 17 10) (by decide +kernel)

private theorem sector0placement0aaabaaaaaaab_excluded : Excluded (pack [140] [161] [98, 266] [266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 7 sector0placement0aaabaaaaaaaba_excluded sector0placement0aaabaaaaaaabb_excluded

private theorem sector0placement0aaabaaaaaaa_excluded : Excluded (pack [140] [161] [98, 140, 266] [266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 1 sector0placement0aaabaaaaaaaa_excluded sector0placement0aaabaaaaaaab_excluded

private theorem sector0placement0aaabaaaaaab_excluded : Excluded (pack [140] [161] [84] [266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 1 (.split 5 2 (.split 4 3 (.split 4 8 (.split 5 3 (.split 5 7 (.split 4 0 (.split 5 0 (.double 8 12 16 17 16 17 12) (.double 5 13 14 10 16 10 11)) (.split 5 0 (.double 5 9 15 11 16 10 11) (.double 5 9 13 11 16 10 16))) (.double 6 13 15 17 15 17 13)) (.double 7 12 14 17 14 17 12)) (.double 5 10 16 17 16 17 10)) (.double 7 9 14 17 14 17 9)) (.double 5 11 16 17 16 17 11)) (.double 6 8 15 17 15 17 8)) (by decide +kernel)

private theorem sector0placement0aaabaaaaaa_excluded : Excluded (pack [140] [161] [84, 98, 140, 266] [266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 4 sector0placement0aaabaaaaaaa_excluded sector0placement0aaabaaaaaab_excluded

private theorem sector0placement0aaabaaaaabaa_excluded : Excluded (pack [140] [161] [161, 273] [266] [140, 161, 266, 273] [84, 98, 140, 266]) :=
  verify_sound (cert := .split 2 4 (.split 4 2 (.split 4 4 (.split 5 4 (.split 5 8 (.split 4 0 (.split 5 1 (.double 5 9 16 11 14 10 11) (.double 5 9 13 11 14 10 14)) (.split 5 1 (.double 8 12 14 17 14 17 12) (.double 5 13 15 10 14 10 11))) (.double 6 13 16 17 16 17 13)) (.double 7 12 15 17 15 17 12)) (.double 7 9 15 17 15 17 9)) (.double 6 8 16 17 16 17 8)) (.split 4 1 (.split 4 5 (.split 5 5 (.split 5 7 (.split 4 0 (.split 5 1 (.double 5 9 13 11 14 10 14) (.double 5 9 15 11 14 10 11)) (.split 5 1 (.double 5 13 16 10 14 10 11) (.double 8 12 14 17 14 17 12))) (.double 6 13 15 17 15 17 13)) (.double 7 12 16 17 16 17 12)) (.double 7 9 16 17 16 17 9)) (.double 6 8 15 17 15 17 8))) (by decide +kernel)

private theorem sector0placement0aaabaaaaabab_excluded : Excluded (pack [140] [161] [161, 273] [266] [140, 161, 266, 273] [161, 273]) :=
  verify_sound (cert := .double 5 11 14 17 14 17 11) (by decide +kernel)

private theorem sector0placement0aaabaaaaaba_excluded : Excluded (pack [140] [161] [161, 273] [266] [140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 0 sector0placement0aaabaaaaabaa_excluded sector0placement0aaabaaaaabab_excluded

private theorem sector0placement0aaabaaaaabb_excluded : Excluded (pack [140] [161] [161, 273] [266] [84, 98] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 10 14 17 14 17 10) (by decide +kernel)

private theorem sector0placement0aaabaaaaab_excluded : Excluded (pack [140] [161] [161, 273] [266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 6 sector0placement0aaabaaaaaba_excluded sector0placement0aaabaaaaabb_excluded

private theorem sector0placement0aaabaaaaa_excluded : Excluded (pack [140] [161] [84, 98, 140, 161, 266, 273] [266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector0placement0aaabaaaaaa_excluded sector0placement0aaabaaaaab_excluded

private theorem sector0placement0aaabaaaabaaa_excluded : Excluded (pack [140] [161] [140] [161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 0 (.split 5 2 (.split 4 4 (.split 4 8 (.split 5 4 (.split 5 6 (.split 4 1 (.split 5 0 (.double 5 8 15 11 16 10 11) (.double 5 8 12 11 16 10 16)) (.split 5 0 (.double 8 11 15 17 15 17 11) (.double 5 12 14 10 16 10 11))) (.double 6 13 14 17 14 17 13)) (.double 7 12 15 17 15 17 12)) (.double 5 10 16 17 16 17 10)) (.double 7 9 15 17 15 17 9)) (.double 5 11 16 17 16 17 11)) (.double 6 8 14 17 14 17 8)) (by decide +kernel)

private theorem sector0placement0aaabaaaabaabaa_excluded : Excluded (pack [140] [161] [98, 266] [161] [84, 98, 266, 273] [84, 140, 161, 273]) :=
  verify_sound (cert := .split 2 3 (.split 4 2 (.split 4 3 (.split 5 3 (.split 5 8 (.split 4 0 (.split 5 0 (.double 5 8 12 11 15 10 15) (.double 5 8 14 11 15 10 11)) (.split 5 0 (.double 5 12 16 10 15 10 11) (.double 8 11 14 17 14 17 11))) (.double 6 13 16 17 16 17 13)) (.double 7 12 14 17 14 17 12)) (.double 7 9 14 17 14 17 9)) (.double 6 8 16 17 16 17 8)) (.split 4 0 (.split 4 5 (.split 5 5 (.split 5 6 (.split 4 1 (.split 5 0 (.double 8 11 16 17 16 17 11) (.double 5 12 14 10 15 10 11)) (.split 5 0 (.double 5 8 16 11 15 10 11) (.double 5 8 12 11 15 10 15))) (.double 6 13 14 17 14 17 13)) (.double 7 12 16 17 16 17 12)) (.double 7 9 16 17 16 17 9)) (.double 6 8 14 17 14 17 8))) (by decide +kernel)

private theorem sector0placement0aaabaaaabaabab_excluded : Excluded (pack [140] [161] [98, 266] [161] [84, 98, 266, 273] [98, 266]) :=
  verify_sound (cert := .double 5 11 15 17 15 17 11) (by decide +kernel)

private theorem sector0placement0aaabaaaabaaba_excluded : Excluded (pack [140] [161] [98, 266] [161] [84, 98, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 1 sector0placement0aaabaaaabaabaa_excluded sector0placement0aaabaaaabaabab_excluded

private theorem sector0placement0aaabaaaabaabb_excluded : Excluded (pack [140] [161] [98, 266] [161] [140, 161] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 10 15 17 15 17 10) (by decide +kernel)

private theorem sector0placement0aaabaaaabaab_excluded : Excluded (pack [140] [161] [98, 266] [161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 7 sector0placement0aaabaaaabaaba_excluded sector0placement0aaabaaaabaabb_excluded

private theorem sector0placement0aaabaaaabaa_excluded : Excluded (pack [140] [161] [98, 140, 266] [161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 1 sector0placement0aaabaaaabaaa_excluded sector0placement0aaabaaaabaab_excluded

private theorem sector0placement0aaabaaaabab_excluded : Excluded (pack [140] [161] [84] [161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 1 (.split 5 2 (.split 4 3 (.split 4 8 (.split 5 3 (.split 5 7 (.split 4 0 (.split 5 0 (.double 5 8 12 11 16 10 16) (.double 5 8 14 11 16 10 11)) (.split 5 0 (.double 5 12 15 10 16 10 11) (.double 8 11 14 17 14 17 11))) (.double 6 13 15 17 15 17 13)) (.double 7 12 14 17 14 17 12)) (.double 5 10 16 17 16 17 10)) (.double 7 9 14 17 14 17 9)) (.double 5 11 16 17 16 17 11)) (.double 6 8 15 17 15 17 8)) (by decide +kernel)

private theorem sector0placement0aaabaaaaba_excluded : Excluded (pack [140] [161] [84, 98, 140, 266] [161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 4 sector0placement0aaabaaaabaa_excluded sector0placement0aaabaaaabab_excluded

private theorem sector0placement0aaabaaaabbaa_excluded : Excluded (pack [140] [161] [161, 273] [161] [140, 161, 266, 273] [84, 98, 140, 266]) :=
  verify_sound (cert := .split 2 4 (.split 4 2 (.split 4 4 (.split 5 4 (.split 5 8 (.split 4 0 (.split 5 1 (.double 5 12 16 10 14 10 11) (.double 8 11 15 17 15 17 11)) (.split 5 1 (.double 5 8 12 11 14 10 14) (.double 5 8 15 11 14 10 11))) (.double 6 13 16 17 16 17 13)) (.double 7 12 15 17 15 17 12)) (.double 7 9 15 17 15 17 9)) (.double 6 8 16 17 16 17 8)) (.split 4 1 (.split 4 5 (.split 5 5 (.split 5 7 (.split 4 0 (.split 5 1 (.double 8 11 16 17 16 17 11) (.double 5 12 15 10 14 10 11)) (.split 5 1 (.double 5 8 16 11 14 10 11) (.double 5 8 12 11 14 10 14))) (.double 6 13 15 17 15 17 13)) (.double 7 12 16 17 16 17 12)) (.double 7 9 16 17 16 17 9)) (.double 6 8 15 17 15 17 8))) (by decide +kernel)

private theorem sector0placement0aaabaaaabbab_excluded : Excluded (pack [140] [161] [161, 273] [161] [140, 161, 266, 273] [161, 273]) :=
  verify_sound (cert := .double 5 11 14 17 14 17 11) (by decide +kernel)

private theorem sector0placement0aaabaaaabba_excluded : Excluded (pack [140] [161] [161, 273] [161] [140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 0 sector0placement0aaabaaaabbaa_excluded sector0placement0aaabaaaabbab_excluded

private theorem sector0placement0aaabaaaabbb_excluded : Excluded (pack [140] [161] [161, 273] [161] [84, 98] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 10 14 17 14 17 10) (by decide +kernel)

private theorem sector0placement0aaabaaaabb_excluded : Excluded (pack [140] [161] [161, 273] [161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 6 sector0placement0aaabaaaabba_excluded sector0placement0aaabaaaabbb_excluded

private theorem sector0placement0aaabaaaab_excluded : Excluded (pack [140] [161] [84, 98, 140, 161, 266, 273] [161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector0placement0aaabaaaaba_excluded sector0placement0aaabaaaabb_excluded

private theorem sector0placement0aaabaaaa_excluded : Excluded (pack [140] [161] [84, 98, 140, 161, 266, 273] [161, 266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 0 sector0placement0aaabaaaaa_excluded sector0placement0aaabaaaab_excluded

private theorem sector0placement0aaabaaab_excluded : Excluded (pack [140] [161] [84, 98, 140, 161, 266, 273] [273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 7 9 12 17 12 17 9) (by decide +kernel)

private theorem sector0placement0aaabaaa_excluded : Excluded (pack [140] [161] [84, 98, 140, 161, 266, 273] [161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 4 sector0placement0aaabaaaa_excluded sector0placement0aaabaaab_excluded

private theorem sector0placement0aaabaab_excluded : Excluded (pack [140] [161] [84, 98, 140, 161, 266, 273] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 6 8 13 17 13 17 8) (by decide +kernel)

private theorem sector0placement0aaabaa_excluded : Excluded (pack [140] [161] [84, 98, 140, 161, 266, 273] [140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 2 sector0placement0aaabaaa_excluded sector0placement0aaabaab_excluded

private theorem sector0placement0aaababaaaaaa_excluded : Excluded (pack [140] [273] [140] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 0 (.split 5 2 (.split 4 4 (.split 4 8 (.split 5 3 (.split 5 7 (.split 4 1 (.split 5 0 (.double 5 12 15 10 16 10 11) (.double 8 13 16 17 16 17 13)) (.split 5 0 (.double 5 9 12 11 16 10 16) (.double 5 9 14 11 16 10 11))) (.double 7 13 15 17 15 17 13)) (.double 6 12 14 17 14 17 12)) (.double 5 10 16 17 16 17 10)) (.double 7 9 15 17 15 17 9)) (.double 5 11 16 17 16 17 11)) (.double 6 8 14 17 14 17 8)) (by decide +kernel)

private theorem sector0placement0aaababaaaaabaa_excluded : Excluded (pack [140] [273] [98, 266] [140] [84, 98, 266, 273] [84, 140, 161, 273]) :=
  verify_sound (cert := .split 2 3 (.split 4 2 (.split 4 3 (.split 5 5 (.split 5 6 (.split 4 0 (.split 5 0 (.double 8 13 15 17 15 17 13) (.double 5 12 14 10 15 10 11)) (.split 5 0 (.double 5 9 16 11 15 10 11) (.double 5 9 12 11 15 10 15))) (.double 7 13 14 17 14 17 13)) (.double 6 12 16 17 16 17 12)) (.double 7 9 14 17 14 17 9)) (.double 6 8 16 17 16 17 8)) (.split 4 0 (.split 4 5 (.split 5 3 (.split 5 8 (.split 4 1 (.split 5 0 (.double 5 9 12 11 15 10 15) (.double 5 9 14 11 15 10 11)) (.split 5 0 (.double 5 12 16 10 15 10 11) (.double 8 13 15 17 15 17 13))) (.double 7 13 16 17 16 17 13)) (.double 6 12 14 17 14 17 12)) (.double 7 9 16 17 16 17 9)) (.double 6 8 14 17 14 17 8))) (by decide +kernel)

private theorem sector0placement0aaababaaaaabab_excluded : Excluded (pack [140] [273] [98, 266] [140] [84, 98, 266, 273] [98, 266]) :=
  verify_sound (cert := .double 5 11 15 17 15 17 11) (by decide +kernel)

private theorem sector0placement0aaababaaaaaba_excluded : Excluded (pack [140] [273] [98, 266] [140] [84, 98, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 1 sector0placement0aaababaaaaabaa_excluded sector0placement0aaababaaaaabab_excluded

private theorem sector0placement0aaababaaaaabb_excluded : Excluded (pack [140] [273] [98, 266] [140] [140, 161] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 10 15 17 15 17 10) (by decide +kernel)

private theorem sector0placement0aaababaaaaab_excluded : Excluded (pack [140] [273] [98, 266] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 7 sector0placement0aaababaaaaaba_excluded sector0placement0aaababaaaaabb_excluded

private theorem sector0placement0aaababaaaaa_excluded : Excluded (pack [140] [273] [98, 140, 266] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 1 sector0placement0aaababaaaaaa_excluded sector0placement0aaababaaaaab_excluded

private theorem sector0placement0aaababaaaab_excluded : Excluded (pack [140] [273] [84] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 1 (.split 5 2 (.split 4 3 (.split 4 8 (.split 5 4 (.split 5 6 (.split 4 0 (.split 5 0 (.double 8 13 16 17 16 17 13) (.double 5 12 14 10 16 10 11)) (.split 5 0 (.double 5 9 15 11 16 10 11) (.double 5 9 12 11 16 10 16))) (.double 7 13 14 17 14 17 13)) (.double 6 12 15 17 15 17 12)) (.double 5 10 16 17 16 17 10)) (.double 7 9 14 17 14 17 9)) (.double 5 11 16 17 16 17 11)) (.double 6 8 15 17 15 17 8)) (by decide +kernel)

private theorem sector0placement0aaababaaaa_excluded : Excluded (pack [140] [273] [84, 98, 140, 266] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 4 sector0placement0aaababaaaaa_excluded sector0placement0aaababaaaab_excluded

private theorem sector0placement0aaababaaabaa_excluded : Excluded (pack [140] [273] [161, 273] [140] [140, 161, 266, 273] [84, 98, 140, 266]) :=
  verify_sound (cert := .split 2 4 (.split 4 2 (.split 4 4 (.split 5 5 (.split 5 7 (.split 4 0 (.split 5 1 (.double 5 9 16 11 14 10 11) (.double 5 9 12 11 14 10 14)) (.split 5 1 (.double 8 13 14 17 14 17 13) (.double 5 12 15 10 14 10 11))) (.double 7 13 15 17 15 17 13)) (.double 6 12 16 17 16 17 12)) (.double 7 9 15 17 15 17 9)) (.double 6 8 16 17 16 17 8)) (.split 4 1 (.split 4 5 (.split 5 4 (.split 5 8 (.split 4 0 (.split 5 1 (.double 5 9 12 11 14 10 14) (.double 5 9 15 11 14 10 11)) (.split 5 1 (.double 5 12 16 10 14 10 11) (.double 8 13 14 17 14 17 13))) (.double 7 13 16 17 16 17 13)) (.double 6 12 15 17 15 17 12)) (.double 7 9 16 17 16 17 9)) (.double 6 8 15 17 15 17 8))) (by decide +kernel)

private theorem sector0placement0aaababaaabab_excluded : Excluded (pack [140] [273] [161, 273] [140] [140, 161, 266, 273] [161, 273]) :=
  verify_sound (cert := .double 5 11 14 17 14 17 11) (by decide +kernel)

private theorem sector0placement0aaababaaaba_excluded : Excluded (pack [140] [273] [161, 273] [140] [140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 0 sector0placement0aaababaaabaa_excluded sector0placement0aaababaaabab_excluded

private theorem sector0placement0aaababaaabb_excluded : Excluded (pack [140] [273] [161, 273] [140] [84, 98] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 10 14 17 14 17 10) (by decide +kernel)

private theorem sector0placement0aaababaaab_excluded : Excluded (pack [140] [273] [161, 273] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 6 sector0placement0aaababaaaba_excluded sector0placement0aaababaaabb_excluded

private theorem sector0placement0aaababaaa_excluded : Excluded (pack [140] [273] [84, 98, 140, 161, 266, 273] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector0placement0aaababaaaa_excluded sector0placement0aaababaaab_excluded

private theorem sector0placement0aaababaabaaa_excluded : Excluded (pack [140] [273] [140] [273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 0 (.split 5 2 (.split 4 4 (.split 4 8 (.split 5 3 (.split 5 7 (.split 4 1 (.split 5 0 (.double 5 8 15 11 16 10 11) (.double 5 8 13 11 16 10 16)) (.split 5 0 (.double 8 11 15 17 15 17 11) (.double 5 13 14 10 16 10 11))) (.double 7 13 15 17 15 17 13)) (.double 6 12 14 17 14 17 12)) (.double 5 10 16 17 16 17 10)) (.double 7 9 15 17 15 17 9)) (.double 5 11 16 17 16 17 11)) (.double 6 8 14 17 14 17 8)) (by decide +kernel)

private theorem sector0placement0aaababaabaabaa_excluded : Excluded (pack [140] [273] [98, 266] [273] [84, 98, 266, 273] [84, 140, 161, 273]) :=
  verify_sound (cert := .split 2 3 (.split 4 2 (.split 4 3 (.split 5 5 (.split 5 6 (.split 4 0 (.split 5 0 (.double 5 8 13 11 15 10 15) (.double 5 8 14 11 15 10 11)) (.split 5 0 (.double 5 13 16 10 15 10 11) (.double 8 11 14 17 14 17 11))) (.double 7 13 14 17 14 17 13)) (.double 6 12 16 17 16 17 12)) (.double 7 9 14 17 14 17 9)) (.double 6 8 16 17 16 17 8)) (.split 4 0 (.split 4 5 (.split 5 3 (.split 5 8 (.split 4 1 (.split 5 0 (.double 8 11 16 17 16 17 11) (.double 5 13 14 10 15 10 11)) (.split 5 0 (.double 5 8 16 11 15 10 11) (.double 5 8 13 11 15 10 15))) (.double 7 13 16 17 16 17 13)) (.double 6 12 14 17 14 17 12)) (.double 7 9 16 17 16 17 9)) (.double 6 8 14 17 14 17 8))) (by decide +kernel)

private theorem sector0placement0aaababaabaabab_excluded : Excluded (pack [140] [273] [98, 266] [273] [84, 98, 266, 273] [98, 266]) :=
  verify_sound (cert := .double 5 11 15 17 15 17 11) (by decide +kernel)

private theorem sector0placement0aaababaabaaba_excluded : Excluded (pack [140] [273] [98, 266] [273] [84, 98, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 1 sector0placement0aaababaabaabaa_excluded sector0placement0aaababaabaabab_excluded

private theorem sector0placement0aaababaabaabb_excluded : Excluded (pack [140] [273] [98, 266] [273] [140, 161] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 10 15 17 15 17 10) (by decide +kernel)

private theorem sector0placement0aaababaabaab_excluded : Excluded (pack [140] [273] [98, 266] [273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 7 sector0placement0aaababaabaaba_excluded sector0placement0aaababaabaabb_excluded

private theorem sector0placement0aaababaabaa_excluded : Excluded (pack [140] [273] [98, 140, 266] [273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 1 sector0placement0aaababaabaaa_excluded sector0placement0aaababaabaab_excluded

private theorem sector0placement0aaababaabab_excluded : Excluded (pack [140] [273] [84] [273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 1 (.split 5 2 (.split 4 3 (.split 4 8 (.split 5 4 (.split 5 6 (.split 4 0 (.split 5 0 (.double 5 8 13 11 16 10 16) (.double 5 8 14 11 16 10 11)) (.split 5 0 (.double 5 13 15 10 16 10 11) (.double 8 11 14 17 14 17 11))) (.double 7 13 14 17 14 17 13)) (.double 6 12 15 17 15 17 12)) (.double 5 10 16 17 16 17 10)) (.double 7 9 14 17 14 17 9)) (.double 5 11 16 17 16 17 11)) (.double 6 8 15 17 15 17 8)) (by decide +kernel)

private theorem sector0placement0aaababaaba_excluded : Excluded (pack [140] [273] [84, 98, 140, 266] [273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 4 sector0placement0aaababaabaa_excluded sector0placement0aaababaabab_excluded

private theorem sector0placement0aaababaabbaa_excluded : Excluded (pack [140] [273] [161, 273] [273] [140, 161, 266, 273] [84, 98, 140, 266]) :=
  verify_sound (cert := .split 2 4 (.split 4 2 (.split 4 4 (.split 5 5 (.split 5 7 (.split 4 0 (.split 5 1 (.double 5 13 16 10 14 10 11) (.double 8 11 15 17 15 17 11)) (.split 5 1 (.double 5 8 13 11 14 10 14) (.double 5 8 15 11 14 10 11))) (.double 7 13 15 17 15 17 13)) (.double 6 12 16 17 16 17 12)) (.double 7 9 15 17 15 17 9)) (.double 6 8 16 17 16 17 8)) (.split 4 1 (.split 4 5 (.split 5 4 (.split 5 8 (.split 4 0 (.split 5 1 (.double 8 11 16 17 16 17 11) (.double 5 13 15 10 14 10 11)) (.split 5 1 (.double 5 8 16 11 14 10 11) (.double 5 8 13 11 14 10 14))) (.double 7 13 16 17 16 17 13)) (.double 6 12 15 17 15 17 12)) (.double 7 9 16 17 16 17 9)) (.double 6 8 15 17 15 17 8))) (by decide +kernel)

private theorem sector0placement0aaababaabbab_excluded : Excluded (pack [140] [273] [161, 273] [273] [140, 161, 266, 273] [161, 273]) :=
  verify_sound (cert := .double 5 11 14 17 14 17 11) (by decide +kernel)

private theorem sector0placement0aaababaabba_excluded : Excluded (pack [140] [273] [161, 273] [273] [140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 0 sector0placement0aaababaabbaa_excluded sector0placement0aaababaabbab_excluded

private theorem sector0placement0aaababaabbb_excluded : Excluded (pack [140] [273] [161, 273] [273] [84, 98] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 10 14 17 14 17 10) (by decide +kernel)

private theorem sector0placement0aaababaabb_excluded : Excluded (pack [140] [273] [161, 273] [273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 6 sector0placement0aaababaabba_excluded sector0placement0aaababaabbb_excluded

private theorem sector0placement0aaababaab_excluded : Excluded (pack [140] [273] [84, 98, 140, 161, 266, 273] [273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector0placement0aaababaaba_excluded sector0placement0aaababaabb_excluded

private theorem sector0placement0aaababaa_excluded : Excluded (pack [140] [273] [84, 98, 140, 161, 266, 273] [140, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 0 sector0placement0aaababaaa_excluded sector0placement0aaababaab_excluded

private theorem sector0placement0aaababab_excluded : Excluded (pack [140] [273] [84, 98, 140, 161, 266, 273] [161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 7 9 13 17 13 17 9) (by decide +kernel)

private theorem sector0placement0aaababa_excluded : Excluded (pack [140] [273] [84, 98, 140, 161, 266, 273] [140, 161, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 5 sector0placement0aaababaa_excluded sector0placement0aaababab_excluded

private theorem sector0placement0aaababb_excluded : Excluded (pack [140] [273] [84, 98, 140, 161, 266, 273] [266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 6 8 12 17 12 17 8) (by decide +kernel)

private theorem sector0placement0aaabab_excluded : Excluded (pack [140] [273] [84, 98, 140, 161, 266, 273] [140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 1 sector0placement0aaababa_excluded sector0placement0aaababb_excluded

private theorem sector0placement0aaaba_excluded : Excluded (pack [140] [161, 273] [84, 98, 140, 161, 266, 273] [140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 1 4 sector0placement0aaabaa_excluded sector0placement0aaabab_excluded

private theorem sector0placement0aaabb_excluded : Excluded (pack [140] [161, 273] [84, 98, 140, 161, 266, 273] [84, 98] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 10 11 17 11 17 10) (by decide +kernel)

private theorem sector0placement0aaab_excluded : Excluded (pack [140] [161, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 6 sector0placement0aaaba_excluded sector0placement0aaabb_excluded

private theorem sector0placement0aaa_excluded : Excluded (pack [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 1 0 sector0placement0aaaa_excluded sector0placement0aaab_excluded

private theorem sector0placement0aabaaaaaaaaaaa_excluded : Excluded (pack [98] [140] [140] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 1 (.split 5 0 (.split 4 5 (.split 4 6 (.split 5 4 (.split 5 8 (.split 4 0 (.split 5 1 (.double 5 8 11 13 16 9 16) (.double 5 8 14 13 16 9 13)) (.split 5 1 (.double 5 11 15 9 16 9 13) (.double 8 13 14 17 14 17 13))) (.double 5 13 16 17 16 17 13)) (.double 7 12 15 17 15 17 12)) (.double 6 10 14 17 14 17 10)) (.double 5 9 16 17 16 17 9)) (.double 6 11 14 17 14 17 11)) (.double 7 8 15 17 15 17 8)) (by decide +kernel)

private theorem sector0placement0aabaaaaaaaaaabaa_excluded : Excluded (pack [98] [140] [98, 266] [140] [98, 140, 161, 266] [84, 98, 266, 273]) :=
  verify_sound (cert := .split 2 3 (.split 4 0 (.split 4 8 (.split 5 2 (.split 5 3 (.split 4 1 (.split 5 0 (.double 5 11 14 9 15 9 13) (.double 8 13 16 17 16 17 13)) (.split 5 0 (.double 5 8 11 13 15 9 15) (.double 5 8 16 13 15 9 13))) (.double 7 12 14 17 14 17 12)) (.double 6 11 16 17 16 17 11)) (.double 6 10 16 17 16 17 10)) (.double 7 8 14 17 14 17 8)) (.split 4 2 (.split 4 6 (.split 5 0 (.split 5 5 (.split 4 0 (.split 5 1 (.double 5 8 14 13 15 9 13) (.double 5 8 11 13 15 9 15)) (.split 5 1 (.double 8 13 14 17 14 17 13) (.double 5 11 16 9 15 9 13))) (.double 7 12 16 17 16 17 12)) (.double 6 11 14 17 14 17 11)) (.double 6 10 14 17 14 17 10)) (.double 7 8 16 17 16 17 8))) (by decide +kernel)

private theorem sector0placement0aabaaaaaaaaaabab_excluded : Excluded (pack [98] [140] [98, 266] [140] [98, 140, 161, 266] [140, 161]) :=
  verify_sound (cert := .double 5 13 15 17 15 17 13) (by decide +kernel)

private theorem sector0placement0aabaaaaaaaaaaba_excluded : Excluded (pack [98] [140] [98, 266] [140] [98, 140, 161, 266] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 7 sector0placement0aabaaaaaaaaaabaa_excluded sector0placement0aabaaaaaaaaaabab_excluded

private theorem sector0placement0aabaaaaaaaaaabb_excluded : Excluded (pack [98] [140] [98, 266] [140] [84, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 9 15 17 15 17 9) (by decide +kernel)

private theorem sector0placement0aabaaaaaaaaaab_excluded : Excluded (pack [98] [140] [98, 266] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 4 sector0placement0aabaaaaaaaaaaba_excluded sector0placement0aabaaaaaaaaaabb_excluded

private theorem sector0placement0aabaaaaaaaaaa_excluded : Excluded (pack [98] [140] [98, 140, 266] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 1 sector0placement0aabaaaaaaaaaaa_excluded sector0placement0aabaaaaaaaaaab_excluded

private theorem sector0placement0aabaaaaaaaaab_excluded : Excluded (pack [98] [140] [84] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 0 (.split 5 1 (.split 4 5 (.split 4 7 (.split 5 3 (.split 5 8 (.split 4 1 (.split 5 0 (.double 5 8 11 13 16 9 16) (.double 5 8 15 13 16 9 13)) (.split 5 0 (.double 5 11 14 9 16 9 13) (.double 8 13 15 17 15 17 13))) (.double 5 13 16 17 16 17 13)) (.double 7 12 14 17 14 17 12)) (.double 6 10 15 17 15 17 10)) (.double 5 9 16 17 16 17 9)) (.double 6 11 15 17 15 17 11)) (.double 7 8 14 17 14 17 8)) (by decide +kernel)

private theorem sector0placement0aabaaaaaaaaa_excluded : Excluded (pack [98] [140] [84, 98, 140, 266] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 4 sector0placement0aabaaaaaaaaaa_excluded sector0placement0aabaaaaaaaaab_excluded

private theorem sector0placement0aabaaaaaaaabaa_excluded : Excluded (pack [98] [140] [161, 273] [140] [84, 98, 161, 273] [140, 161, 266, 273]) :=
  verify_sound (cert := .split 2 4 (.split 4 1 (.split 4 8 (.split 5 2 (.split 5 4 (.split 4 0 (.split 5 0 (.double 8 13 16 17 16 17 13) (.double 5 11 15 9 14 9 13)) (.split 5 0 (.double 5 8 16 13 14 9 13) (.double 5 8 11 13 14 9 14))) (.double 7 12 15 17 15 17 12)) (.double 6 11 16 17 16 17 11)) (.double 6 10 16 17 16 17 10)) (.double 7 8 15 17 15 17 8)) (.split 4 2 (.split 4 7 (.split 5 1 (.split 5 5 (.split 4 0 (.split 5 0 (.double 8 13 15 17 15 17 13) (.double 5 11 16 9 14 9 13)) (.split 5 0 (.double 5 8 15 13 14 9 13) (.double 5 8 11 13 14 9 14))) (.double 7 12 16 17 16 17 12)) (.double 6 11 15 17 15 17 11)) (.double 6 10 15 17 15 17 10)) (.double 7 8 16 17 16 17 8))) (by decide +kernel)

private theorem sector0placement0aabaaaaaaaabab_excluded : Excluded (pack [98] [140] [161, 273] [140] [84, 98, 161, 273] [84, 98]) :=
  verify_sound (cert := .double 5 13 14 17 14 17 13) (by decide +kernel)

private theorem sector0placement0aabaaaaaaaaba_excluded : Excluded (pack [98] [140] [161, 273] [140] [84, 98, 161, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 6 sector0placement0aabaaaaaaaabaa_excluded sector0placement0aabaaaaaaaabab_excluded

private theorem sector0placement0aabaaaaaaaabb_excluded : Excluded (pack [98] [140] [161, 273] [140] [140, 266] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 9 14 17 14 17 9) (by decide +kernel)

private theorem sector0placement0aabaaaaaaaab_excluded : Excluded (pack [98] [140] [161, 273] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 3 sector0placement0aabaaaaaaaaba_excluded sector0placement0aabaaaaaaaabb_excluded

private theorem sector0placement0aabaaaaaaaa_excluded : Excluded (pack [98] [140] [84, 98, 140, 161, 266, 273] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector0placement0aabaaaaaaaaa_excluded sector0placement0aabaaaaaaaab_excluded

private theorem sector0placement0aabaaaaaaabaaa_excluded : Excluded (pack [98] [140] [140] [273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 1 (.split 5 0 (.split 4 5 (.split 4 6 (.split 5 4 (.split 5 8 (.split 4 0 (.split 5 1 (.double 8 11 16 17 16 17 11) (.double 5 12 14 9 16 9 13)) (.split 5 1 (.double 5 10 15 13 16 9 13) (.double 5 10 12 13 16 9 16))) (.double 5 13 16 17 16 17 13)) (.double 7 12 15 17 15 17 12)) (.double 6 10 14 17 14 17 10)) (.double 5 9 16 17 16 17 9)) (.double 6 11 14 17 14 17 11)) (.double 7 8 15 17 15 17 8)) (by decide +kernel)

private theorem sector0placement0aabaaaaaaabaabaa_excluded : Excluded (pack [98] [140] [98, 266] [273] [98, 140, 161, 266] [84, 98, 266, 273]) :=
  verify_sound (cert := .split 2 3 (.split 4 0 (.split 4 8 (.split 5 2 (.split 5 3 (.split 4 1 (.split 5 0 (.double 5 10 14 13 15 9 13) (.double 5 10 12 13 15 9 15)) (.split 5 0 (.double 8 11 15 17 15 17 11) (.double 5 12 16 9 15 9 13))) (.double 7 12 14 17 14 17 12)) (.double 6 11 16 17 16 17 11)) (.double 6 10 16 17 16 17 10)) (.double 7 8 14 17 14 17 8)) (.split 4 2 (.split 4 6 (.split 5 0 (.split 5 5 (.split 4 0 (.split 5 1 (.double 5 12 14 9 15 9 13) (.double 8 11 15 17 15 17 11)) (.split 5 1 (.double 5 10 12 13 15 9 15) (.double 5 10 16 13 15 9 13))) (.double 7 12 16 17 16 17 12)) (.double 6 11 14 17 14 17 11)) (.double 6 10 14 17 14 17 10)) (.double 7 8 16 17 16 17 8))) (by decide +kernel)

private theorem sector0placement0aabaaaaaaabaabab_excluded : Excluded (pack [98] [140] [98, 266] [273] [98, 140, 161, 266] [140, 161]) :=
  verify_sound (cert := .double 5 13 15 17 15 17 13) (by decide +kernel)

private theorem sector0placement0aabaaaaaaabaaba_excluded : Excluded (pack [98] [140] [98, 266] [273] [98, 140, 161, 266] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 7 sector0placement0aabaaaaaaabaabaa_excluded sector0placement0aabaaaaaaabaabab_excluded

private theorem sector0placement0aabaaaaaaabaabb_excluded : Excluded (pack [98] [140] [98, 266] [273] [84, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 9 15 17 15 17 9) (by decide +kernel)

private theorem sector0placement0aabaaaaaaabaab_excluded : Excluded (pack [98] [140] [98, 266] [273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 4 sector0placement0aabaaaaaaabaaba_excluded sector0placement0aabaaaaaaabaabb_excluded

private theorem sector0placement0aabaaaaaaabaa_excluded : Excluded (pack [98] [140] [98, 140, 266] [273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 1 sector0placement0aabaaaaaaabaaa_excluded sector0placement0aabaaaaaaabaab_excluded

private theorem sector0placement0aabaaaaaaabab_excluded : Excluded (pack [98] [140] [84] [273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 0 (.split 5 1 (.split 4 5 (.split 4 7 (.split 5 3 (.split 5 8 (.split 4 1 (.split 5 0 (.double 8 11 16 17 16 17 11) (.double 5 12 15 9 16 9 13)) (.split 5 0 (.double 5 10 14 13 16 9 13) (.double 5 10 12 13 16 9 16))) (.double 5 13 16 17 16 17 13)) (.double 7 12 14 17 14 17 12)) (.double 6 10 15 17 15 17 10)) (.double 5 9 16 17 16 17 9)) (.double 6 11 15 17 15 17 11)) (.double 7 8 14 17 14 17 8)) (by decide +kernel)

private theorem sector0placement0aabaaaaaaaba_excluded : Excluded (pack [98] [140] [84, 98, 140, 266] [273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 4 sector0placement0aabaaaaaaabaa_excluded sector0placement0aabaaaaaaabab_excluded

private theorem sector0placement0aabaaaaaaabbaa_excluded : Excluded (pack [98] [140] [161, 273] [273] [84, 98, 161, 273] [140, 161, 266, 273]) :=
  verify_sound (cert := .split 2 4 (.split 4 1 (.split 4 8 (.split 5 2 (.split 5 4 (.split 4 0 (.split 5 0 (.double 5 10 12 13 14 9 14) (.double 5 10 15 13 14 9 13)) (.split 5 0 (.double 5 12 16 9 14 9 13) (.double 8 11 14 17 14 17 11))) (.double 7 12 15 17 15 17 12)) (.double 6 11 16 17 16 17 11)) (.double 6 10 16 17 16 17 10)) (.double 7 8 15 17 15 17 8)) (.split 4 2 (.split 4 7 (.split 5 1 (.split 5 5 (.split 4 0 (.split 5 0 (.double 5 10 12 13 14 9 14) (.double 5 10 16 13 14 9 13)) (.split 5 0 (.double 5 12 15 9 14 9 13) (.double 8 11 14 17 14 17 11))) (.double 7 12 16 17 16 17 12)) (.double 6 11 15 17 15 17 11)) (.double 6 10 15 17 15 17 10)) (.double 7 8 16 17 16 17 8))) (by decide +kernel)

private theorem sector0placement0aabaaaaaaabbab_excluded : Excluded (pack [98] [140] [161, 273] [273] [84, 98, 161, 273] [84, 98]) :=
  verify_sound (cert := .double 5 13 14 17 14 17 13) (by decide +kernel)

private theorem sector0placement0aabaaaaaaabba_excluded : Excluded (pack [98] [140] [161, 273] [273] [84, 98, 161, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 6 sector0placement0aabaaaaaaabbaa_excluded sector0placement0aabaaaaaaabbab_excluded

private theorem sector0placement0aabaaaaaaabbb_excluded : Excluded (pack [98] [140] [161, 273] [273] [140, 266] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 9 14 17 14 17 9) (by decide +kernel)

private theorem sector0placement0aabaaaaaaabb_excluded : Excluded (pack [98] [140] [161, 273] [273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 3 sector0placement0aabaaaaaaabba_excluded sector0placement0aabaaaaaaabbb_excluded

private theorem sector0placement0aabaaaaaaab_excluded : Excluded (pack [98] [140] [84, 98, 140, 161, 266, 273] [273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector0placement0aabaaaaaaaba_excluded sector0placement0aabaaaaaaabb_excluded

private theorem sector0placement0aabaaaaaaa_excluded : Excluded (pack [98] [140] [84, 98, 140, 161, 266, 273] [140, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 0 sector0placement0aabaaaaaaaa_excluded sector0placement0aabaaaaaaab_excluded

private theorem sector0placement0aabaaaaaab_excluded : Excluded (pack [98] [140] [84, 98, 140, 161, 266, 273] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 6 10 11 17 11 17 10) (by decide +kernel)

private theorem sector0placement0aabaaaaaa_excluded : Excluded (pack [98] [140] [84, 98, 140, 161, 266, 273] [84, 140, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 6 sector0placement0aabaaaaaaa_excluded sector0placement0aabaaaaaab_excluded


end DegreeFour
