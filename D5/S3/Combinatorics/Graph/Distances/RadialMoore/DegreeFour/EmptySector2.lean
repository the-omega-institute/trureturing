/- GID: D5/S3/Combinatorics/Graph/Distances/RadialMoore/DegreeFour/EmptySector2
   generality: I
   mirror-B: none(waiver:covered-by-degree-four-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Distances/RadialMoore/DegreeFourRefutation.result; instance=D5/S3/Combinatorics/Graph/Distances/RadialMoore/DegreeFour/Boundary.every_sector_excluded
   digest: Check short-walk exclusion certificates for the listed block choices. -/

module

import all D5.S3.Combinatorics.Graph.Distances.RadialMoore.DegreeFour.EmptySector1

namespace DegreeFour
set_option maxHeartbeats 0
set_option maxRecDepth 10000

set_option cbv.maxSteps 400000
private theorem sector0placement0aabaaaaab_excluded : Excluded (pack [98] [140] [84, 98, 140, 161, 266, 273] [161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 9 13 17 13 17 9) (by decide +kernel)

private theorem sector0placement0aabaaaaa_excluded : Excluded (pack [98] [140] [84, 98, 140, 161, 266, 273] [84, 140, 161, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 5 sector0placement0aabaaaaaa_excluded sector0placement0aabaaaaab_excluded

private theorem sector0placement0aabaaaab_excluded : Excluded (pack [98] [140] [84, 98, 140, 161, 266, 273] [98, 266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 7 8 12 17 12 17 8) (by decide +kernel)

private theorem sector0placement0aabaaaa_excluded : Excluded (pack [98] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 1 sector0placement0aabaaaaa_excluded sector0placement0aabaaaab_excluded

private theorem sector0placement0aabaaabaaaaaaaa_excluded : Excluded (pack [98] [98] [140] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 1 (.split 5 1 (.split 4 5 (.split 4 6 (.split 5 5 (.split 5 6 (.split 4 0 (.split 5 0 (.double 5 11 14 9 16 9 12) (.double 8 13 16 17 16 17 13)) (.split 5 0 (.double 5 10 11 12 16 9 16) (.double 5 10 15 12 16 9 12))) (.double 6 13 14 17 14 17 13)) (.double 5 12 16 17 16 17 12)) (.double 6 10 14 17 14 17 10)) (.double 5 9 16 17 16 17 9)) (.double 7 11 15 17 15 17 11)) (.double 7 8 15 17 15 17 8)) (by decide +kernel)

private theorem sector0placement0aabaaabaaaaaaabaa_excluded : Excluded (pack [98] [98] [98, 266] [140] [98, 140, 161, 266] [98, 140, 161, 266]) :=
  verify_sound (cert := .split 2 3 (.split 4 0 (.split 4 8 (.split 5 0 (.split 5 8 (.split 4 1 (.split 5 1 (.double 5 10 14 12 15 9 12) (.double 5 10 11 12 15 9 15)) (.split 5 1 (.double 8 13 15 17 15 17 13) (.double 5 11 16 9 15 9 12))) (.double 6 13 16 17 16 17 13)) (.double 7 11 14 17 14 17 11)) (.double 6 10 16 17 16 17 10)) (.double 7 8 14 17 14 17 8)) (.split 4 2 (.split 4 6 (.split 5 2 (.split 5 6 (.split 4 0 (.split 5 0 (.double 5 11 14 9 15 9 12) (.double 8 13 15 17 15 17 13)) (.split 5 0 (.double 5 10 11 12 15 9 15) (.double 5 10 16 12 15 9 12))) (.double 6 13 14 17 14 17 13)) (.double 7 11 16 17 16 17 11)) (.double 6 10 14 17 14 17 10)) (.double 7 8 16 17 16 17 8))) (by decide +kernel)

private theorem sector0placement0aabaaabaaaaaaabab_excluded : Excluded (pack [98] [98] [98, 266] [140] [98, 140, 161, 266] [84, 273]) :=
  verify_sound (cert := .double 5 12 15 17 15 17 12) (by decide +kernel)

private theorem sector0placement0aabaaabaaaaaaaba_excluded : Excluded (pack [98] [98] [98, 266] [140] [98, 140, 161, 266] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 4 sector0placement0aabaaabaaaaaaabaa_excluded sector0placement0aabaaabaaaaaaabab_excluded

private theorem sector0placement0aabaaabaaaaaaabb_excluded : Excluded (pack [98] [98] [98, 266] [140] [84, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 9 15 17 15 17 9) (by decide +kernel)

private theorem sector0placement0aabaaabaaaaaaab_excluded : Excluded (pack [98] [98] [98, 266] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 4 sector0placement0aabaaabaaaaaaaba_excluded sector0placement0aabaaabaaaaaaabb_excluded

private theorem sector0placement0aabaaabaaaaaaa_excluded : Excluded (pack [98] [98] [98, 140, 266] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 1 sector0placement0aabaaabaaaaaaaa_excluded sector0placement0aabaaabaaaaaaab_excluded

private theorem sector0placement0aabaaabaaaaaab_excluded : Excluded (pack [98] [98] [84] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 0 (.split 5 0 (.split 4 5 (.split 4 7 (.split 5 5 (.split 5 7 (.split 4 1 (.split 5 1 (.double 5 11 15 9 16 9 12) (.double 8 13 16 17 16 17 13)) (.split 5 1 (.double 5 10 11 12 16 9 16) (.double 5 10 14 12 16 9 12))) (.double 6 13 15 17 15 17 13)) (.double 5 12 16 17 16 17 12)) (.double 6 10 15 17 15 17 10)) (.double 5 9 16 17 16 17 9)) (.double 7 11 14 17 14 17 11)) (.double 7 8 14 17 14 17 8)) (by decide +kernel)

private theorem sector0placement0aabaaabaaaaaa_excluded : Excluded (pack [98] [98] [84, 98, 140, 266] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 4 sector0placement0aabaaabaaaaaaa_excluded sector0placement0aabaaabaaaaaab_excluded

private theorem sector0placement0aabaaabaaaaabaa_excluded : Excluded (pack [98] [98] [161, 273] [140] [84, 98, 161, 273] [84, 98, 161, 273]) :=
  verify_sound (cert := .split 2 4 (.split 4 1 (.split 4 8 (.split 5 1 (.split 5 8 (.split 4 0 (.split 5 0 (.double 5 10 15 12 14 9 12) (.double 5 10 11 12 14 9 14)) (.split 5 0 (.double 8 13 14 17 14 17 13) (.double 5 11 16 9 14 9 12))) (.double 6 13 16 17 16 17 13)) (.double 7 11 15 17 15 17 11)) (.double 6 10 16 17 16 17 10)) (.double 7 8 15 17 15 17 8)) (.split 4 2 (.split 4 7 (.split 5 2 (.split 5 7 (.split 4 0 (.split 5 0 (.double 5 10 16 12 14 9 12) (.double 5 10 11 12 14 9 14)) (.split 5 0 (.double 8 13 14 17 14 17 13) (.double 5 11 15 9 14 9 12))) (.double 6 13 15 17 15 17 13)) (.double 7 11 16 17 16 17 11)) (.double 6 10 15 17 15 17 10)) (.double 7 8 16 17 16 17 8))) (by decide +kernel)

private theorem sector0placement0aabaaabaaaaabab_excluded : Excluded (pack [98] [98] [161, 273] [140] [84, 98, 161, 273] [140, 266]) :=
  verify_sound (cert := .double 5 12 14 17 14 17 12) (by decide +kernel)

private theorem sector0placement0aabaaabaaaaaba_excluded : Excluded (pack [98] [98] [161, 273] [140] [84, 98, 161, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 3 sector0placement0aabaaabaaaaabaa_excluded sector0placement0aabaaabaaaaabab_excluded

private theorem sector0placement0aabaaabaaaaabb_excluded : Excluded (pack [98] [98] [161, 273] [140] [140, 266] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 9 14 17 14 17 9) (by decide +kernel)

private theorem sector0placement0aabaaabaaaaab_excluded : Excluded (pack [98] [98] [161, 273] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 3 sector0placement0aabaaabaaaaaba_excluded sector0placement0aabaaabaaaaabb_excluded

private theorem sector0placement0aabaaabaaaaa_excluded : Excluded (pack [98] [98] [84, 98, 140, 161, 266, 273] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector0placement0aabaaabaaaaaa_excluded sector0placement0aabaaabaaaaab_excluded

private theorem sector0placement0aabaaabaaaabaaa_excluded : Excluded (pack [98] [98] [140] [98] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 1 (.split 5 1 (.split 4 5 (.split 4 6 (.split 5 5 (.split 5 6 (.split 4 0 (.split 5 0 (.double 5 8 14 12 16 9 12) (.double 5 8 13 12 16 9 16)) (.split 5 0 (.double 8 12 14 17 14 17 12) (.double 5 13 15 9 16 9 12))) (.double 6 13 14 17 14 17 13)) (.double 5 12 16 17 16 17 12)) (.double 6 10 14 17 14 17 10)) (.double 5 9 16 17 16 17 9)) (.double 7 11 15 17 15 17 11)) (.double 7 8 15 17 15 17 8)) (by decide +kernel)

private theorem sector0placement0aabaaabaaaabaabaa_excluded : Excluded (pack [98] [98] [98, 266] [98] [98, 140, 161, 266] [98, 140, 161, 266]) :=
  verify_sound (cert := .split 2 3 (.split 4 0 (.split 4 8 (.split 5 0 (.split 5 8 (.split 4 1 (.split 5 1 (.double 5 13 14 9 15 9 12) (.double 8 12 16 17 16 17 12)) (.split 5 1 (.double 5 8 13 12 15 9 15) (.double 5 8 16 12 15 9 12))) (.double 6 13 16 17 16 17 13)) (.double 7 11 14 17 14 17 11)) (.double 6 10 16 17 16 17 10)) (.double 7 8 14 17 14 17 8)) (.split 4 2 (.split 4 6 (.split 5 2 (.split 5 6 (.split 4 0 (.split 5 0 (.double 5 8 14 12 15 9 12) (.double 5 8 13 12 15 9 15)) (.split 5 0 (.double 8 12 14 17 14 17 12) (.double 5 13 16 9 15 9 12))) (.double 6 13 14 17 14 17 13)) (.double 7 11 16 17 16 17 11)) (.double 6 10 14 17 14 17 10)) (.double 7 8 16 17 16 17 8))) (by decide +kernel)

private theorem sector0placement0aabaaabaaaabaabab_excluded : Excluded (pack [98] [98] [98, 266] [98] [98, 140, 161, 266] [84, 273]) :=
  verify_sound (cert := .double 5 12 15 17 15 17 12) (by decide +kernel)

private theorem sector0placement0aabaaabaaaabaaba_excluded : Excluded (pack [98] [98] [98, 266] [98] [98, 140, 161, 266] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 4 sector0placement0aabaaabaaaabaabaa_excluded sector0placement0aabaaabaaaabaabab_excluded

private theorem sector0placement0aabaaabaaaabaabb_excluded : Excluded (pack [98] [98] [98, 266] [98] [84, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 9 15 17 15 17 9) (by decide +kernel)

private theorem sector0placement0aabaaabaaaabaab_excluded : Excluded (pack [98] [98] [98, 266] [98] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 4 sector0placement0aabaaabaaaabaaba_excluded sector0placement0aabaaabaaaabaabb_excluded

private theorem sector0placement0aabaaabaaaabaa_excluded : Excluded (pack [98] [98] [98, 140, 266] [98] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 1 sector0placement0aabaaabaaaabaaa_excluded sector0placement0aabaaabaaaabaab_excluded

private theorem sector0placement0aabaaabaaaabab_excluded : Excluded (pack [98] [98] [84] [98] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 0 (.split 5 0 (.split 4 5 (.split 4 7 (.split 5 5 (.split 5 7 (.split 4 1 (.split 5 1 (.double 5 8 15 12 16 9 12) (.double 5 8 13 12 16 9 16)) (.split 5 1 (.double 8 12 15 17 15 17 12) (.double 5 13 14 9 16 9 12))) (.double 6 13 15 17 15 17 13)) (.double 5 12 16 17 16 17 12)) (.double 6 10 15 17 15 17 10)) (.double 5 9 16 17 16 17 9)) (.double 7 11 14 17 14 17 11)) (.double 7 8 14 17 14 17 8)) (by decide +kernel)

private theorem sector0placement0aabaaabaaaaba_excluded : Excluded (pack [98] [98] [84, 98, 140, 266] [98] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 4 sector0placement0aabaaabaaaabaa_excluded sector0placement0aabaaabaaaabab_excluded

private theorem sector0placement0aabaaabaaaabbaa_excluded : Excluded (pack [98] [98] [161, 273] [98] [84, 98, 161, 273] [84, 98, 161, 273]) :=
  verify_sound (cert := .split 2 4 (.split 4 1 (.split 4 8 (.split 5 1 (.split 5 8 (.split 4 0 (.split 5 0 (.double 5 13 15 9 14 9 12) (.double 8 12 16 17 16 17 12)) (.split 5 0 (.double 5 8 13 12 14 9 14) (.double 5 8 16 12 14 9 12))) (.double 6 13 16 17 16 17 13)) (.double 7 11 15 17 15 17 11)) (.double 6 10 16 17 16 17 10)) (.double 7 8 15 17 15 17 8)) (.split 4 2 (.split 4 7 (.split 5 2 (.split 5 7 (.split 4 0 (.split 5 0 (.double 5 13 16 9 14 9 12) (.double 8 12 15 17 15 17 12)) (.split 5 0 (.double 5 8 13 12 14 9 14) (.double 5 8 15 12 14 9 12))) (.double 6 13 15 17 15 17 13)) (.double 7 11 16 17 16 17 11)) (.double 6 10 15 17 15 17 10)) (.double 7 8 16 17 16 17 8))) (by decide +kernel)

private theorem sector0placement0aabaaabaaaabbab_excluded : Excluded (pack [98] [98] [161, 273] [98] [84, 98, 161, 273] [140, 266]) :=
  verify_sound (cert := .double 5 12 14 17 14 17 12) (by decide +kernel)

private theorem sector0placement0aabaaabaaaabba_excluded : Excluded (pack [98] [98] [161, 273] [98] [84, 98, 161, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 3 sector0placement0aabaaabaaaabbaa_excluded sector0placement0aabaaabaaaabbab_excluded

private theorem sector0placement0aabaaabaaaabbb_excluded : Excluded (pack [98] [98] [161, 273] [98] [140, 266] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 9 14 17 14 17 9) (by decide +kernel)

private theorem sector0placement0aabaaabaaaabb_excluded : Excluded (pack [98] [98] [161, 273] [98] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 3 sector0placement0aabaaabaaaabba_excluded sector0placement0aabaaabaaaabbb_excluded

private theorem sector0placement0aabaaabaaaab_excluded : Excluded (pack [98] [98] [84, 98, 140, 161, 266, 273] [98] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector0placement0aabaaabaaaaba_excluded sector0placement0aabaaabaaaabb_excluded

private theorem sector0placement0aabaaabaaaa_excluded : Excluded (pack [98] [98] [84, 98, 140, 161, 266, 273] [98, 140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 1 sector0placement0aabaaabaaaaa_excluded sector0placement0aabaaabaaaab_excluded

private theorem sector0placement0aabaaabaaab_excluded : Excluded (pack [98] [98] [84, 98, 140, 161, 266, 273] [266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 6 10 13 17 13 17 10) (by decide +kernel)

private theorem sector0placement0aabaaabaaa_excluded : Excluded (pack [98] [98] [84, 98, 140, 161, 266, 273] [98, 140, 266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 8 sector0placement0aabaaabaaaa_excluded sector0placement0aabaaabaaab_excluded

private theorem sector0placement0aabaaabaab_excluded : Excluded (pack [98] [98] [84, 98, 140, 161, 266, 273] [161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 7 8 11 17 11 17 8) (by decide +kernel)

private theorem sector0placement0aabaaabaa_excluded : Excluded (pack [98] [98] [84, 98, 140, 161, 266, 273] [98, 140, 161, 266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 0 sector0placement0aabaaabaaa_excluded sector0placement0aabaaabaab_excluded

private theorem sector0placement0aabaaababaaaaaa_excluded : Excluded (pack [98] [266] [140] [266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 1 (.split 5 0 (.split 4 5 (.split 4 6 (.split 5 5 (.split 5 7 (.split 4 0 (.split 5 1 (.double 5 8 11 12 16 9 16) (.double 5 8 14 12 16 9 12)) (.split 5 1 (.double 5 11 15 9 16 9 12) (.double 8 12 14 17 14 17 12))) (.double 7 13 15 17 15 17 13)) (.double 5 12 16 17 16 17 12)) (.double 6 10 14 17 14 17 10)) (.double 5 9 16 17 16 17 9)) (.double 6 11 14 17 14 17 11)) (.double 7 8 15 17 15 17 8)) (by decide +kernel)

private theorem sector0placement0aabaaababaaaaabaa_excluded : Excluded (pack [98] [266] [98, 266] [266] [98, 140, 161, 266] [98, 140, 161, 266]) :=
  verify_sound (cert := .split 2 3 (.split 4 0 (.split 4 8 (.split 5 2 (.split 5 6 (.split 4 1 (.split 5 0 (.double 5 11 14 9 15 9 12) (.double 8 12 16 17 16 17 12)) (.split 5 0 (.double 5 8 11 12 15 9 15) (.double 5 8 16 12 15 9 12))) (.double 7 13 14 17 14 17 13)) (.double 6 11 16 17 16 17 11)) (.double 6 10 16 17 16 17 10)) (.double 7 8 14 17 14 17 8)) (.split 4 2 (.split 4 6 (.split 5 0 (.split 5 8 (.split 4 0 (.split 5 1 (.double 5 8 14 12 15 9 12) (.double 5 8 11 12 15 9 15)) (.split 5 1 (.double 8 12 14 17 14 17 12) (.double 5 11 16 9 15 9 12))) (.double 7 13 16 17 16 17 13)) (.double 6 11 14 17 14 17 11)) (.double 6 10 14 17 14 17 10)) (.double 7 8 16 17 16 17 8))) (by decide +kernel)

private theorem sector0placement0aabaaababaaaaabab_excluded : Excluded (pack [98] [266] [98, 266] [266] [98, 140, 161, 266] [84, 273]) :=
  verify_sound (cert := .double 5 12 15 17 15 17 12) (by decide +kernel)

private theorem sector0placement0aabaaababaaaaaba_excluded : Excluded (pack [98] [266] [98, 266] [266] [98, 140, 161, 266] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 4 sector0placement0aabaaababaaaaabaa_excluded sector0placement0aabaaababaaaaabab_excluded

private theorem sector0placement0aabaaababaaaaabb_excluded : Excluded (pack [98] [266] [98, 266] [266] [84, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 9 15 17 15 17 9) (by decide +kernel)

private theorem sector0placement0aabaaababaaaaab_excluded : Excluded (pack [98] [266] [98, 266] [266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 4 sector0placement0aabaaababaaaaaba_excluded sector0placement0aabaaababaaaaabb_excluded

private theorem sector0placement0aabaaababaaaaa_excluded : Excluded (pack [98] [266] [98, 140, 266] [266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 1 sector0placement0aabaaababaaaaaa_excluded sector0placement0aabaaababaaaaab_excluded

private theorem sector0placement0aabaaababaaaab_excluded : Excluded (pack [98] [266] [84] [266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 0 (.split 5 1 (.split 4 5 (.split 4 7 (.split 5 5 (.split 5 6 (.split 4 1 (.split 5 0 (.double 5 8 11 12 16 9 16) (.double 5 8 15 12 16 9 12)) (.split 5 0 (.double 5 11 14 9 16 9 12) (.double 8 12 15 17 15 17 12))) (.double 7 13 14 17 14 17 13)) (.double 5 12 16 17 16 17 12)) (.double 6 10 15 17 15 17 10)) (.double 5 9 16 17 16 17 9)) (.double 6 11 15 17 15 17 11)) (.double 7 8 14 17 14 17 8)) (by decide +kernel)

private theorem sector0placement0aabaaababaaaa_excluded : Excluded (pack [98] [266] [84, 98, 140, 266] [266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 4 sector0placement0aabaaababaaaaa_excluded sector0placement0aabaaababaaaab_excluded

private theorem sector0placement0aabaaababaaabaa_excluded : Excluded (pack [98] [266] [161, 273] [266] [84, 98, 161, 273] [84, 98, 161, 273]) :=
  verify_sound (cert := .split 2 4 (.split 4 1 (.split 4 8 (.split 5 2 (.split 5 7 (.split 4 0 (.split 5 0 (.double 8 12 16 17 16 17 12) (.double 5 11 15 9 14 9 12)) (.split 5 0 (.double 5 8 16 12 14 9 12) (.double 5 8 11 12 14 9 14))) (.double 7 13 15 17 15 17 13)) (.double 6 11 16 17 16 17 11)) (.double 6 10 16 17 16 17 10)) (.double 7 8 15 17 15 17 8)) (.split 4 2 (.split 4 7 (.split 5 1 (.split 5 8 (.split 4 0 (.split 5 0 (.double 8 12 15 17 15 17 12) (.double 5 11 16 9 14 9 12)) (.split 5 0 (.double 5 8 15 12 14 9 12) (.double 5 8 11 12 14 9 14))) (.double 7 13 16 17 16 17 13)) (.double 6 11 15 17 15 17 11)) (.double 6 10 15 17 15 17 10)) (.double 7 8 16 17 16 17 8))) (by decide +kernel)

private theorem sector0placement0aabaaababaaabab_excluded : Excluded (pack [98] [266] [161, 273] [266] [84, 98, 161, 273] [140, 266]) :=
  verify_sound (cert := .double 5 12 14 17 14 17 12) (by decide +kernel)

private theorem sector0placement0aabaaababaaaba_excluded : Excluded (pack [98] [266] [161, 273] [266] [84, 98, 161, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 3 sector0placement0aabaaababaaabaa_excluded sector0placement0aabaaababaaabab_excluded

private theorem sector0placement0aabaaababaaabb_excluded : Excluded (pack [98] [266] [161, 273] [266] [140, 266] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 9 14 17 14 17 9) (by decide +kernel)

private theorem sector0placement0aabaaababaaab_excluded : Excluded (pack [98] [266] [161, 273] [266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 3 sector0placement0aabaaababaaaba_excluded sector0placement0aabaaababaaabb_excluded

private theorem sector0placement0aabaaababaaa_excluded : Excluded (pack [98] [266] [84, 98, 140, 161, 266, 273] [266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector0placement0aabaaababaaaa_excluded sector0placement0aabaaababaaab_excluded

private theorem sector0placement0aabaaababaabaaa_excluded : Excluded (pack [98] [266] [140] [161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 1 (.split 5 0 (.split 4 5 (.split 4 6 (.split 5 5 (.split 5 7 (.split 4 0 (.split 5 1 (.double 8 11 16 17 16 17 11) (.double 5 13 14 9 16 9 12)) (.split 5 1 (.double 5 10 15 12 16 9 12) (.double 5 10 13 12 16 9 16))) (.double 7 13 15 17 15 17 13)) (.double 5 12 16 17 16 17 12)) (.double 6 10 14 17 14 17 10)) (.double 5 9 16 17 16 17 9)) (.double 6 11 14 17 14 17 11)) (.double 7 8 15 17 15 17 8)) (by decide +kernel)

private theorem sector0placement0aabaaababaabaabaa_excluded : Excluded (pack [98] [266] [98, 266] [161] [98, 140, 161, 266] [98, 140, 161, 266]) :=
  verify_sound (cert := .split 2 3 (.split 4 0 (.split 4 8 (.split 5 2 (.split 5 6 (.split 4 1 (.split 5 0 (.double 5 10 14 12 15 9 12) (.double 5 10 13 12 15 9 15)) (.split 5 0 (.double 8 11 15 17 15 17 11) (.double 5 13 16 9 15 9 12))) (.double 7 13 14 17 14 17 13)) (.double 6 11 16 17 16 17 11)) (.double 6 10 16 17 16 17 10)) (.double 7 8 14 17 14 17 8)) (.split 4 2 (.split 4 6 (.split 5 0 (.split 5 8 (.split 4 0 (.split 5 1 (.double 5 13 14 9 15 9 12) (.double 8 11 15 17 15 17 11)) (.split 5 1 (.double 5 10 13 12 15 9 15) (.double 5 10 16 12 15 9 12))) (.double 7 13 16 17 16 17 13)) (.double 6 11 14 17 14 17 11)) (.double 6 10 14 17 14 17 10)) (.double 7 8 16 17 16 17 8))) (by decide +kernel)

private theorem sector0placement0aabaaababaabaabab_excluded : Excluded (pack [98] [266] [98, 266] [161] [98, 140, 161, 266] [84, 273]) :=
  verify_sound (cert := .double 5 12 15 17 15 17 12) (by decide +kernel)

private theorem sector0placement0aabaaababaabaaba_excluded : Excluded (pack [98] [266] [98, 266] [161] [98, 140, 161, 266] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 4 sector0placement0aabaaababaabaabaa_excluded sector0placement0aabaaababaabaabab_excluded

private theorem sector0placement0aabaaababaabaabb_excluded : Excluded (pack [98] [266] [98, 266] [161] [84, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 9 15 17 15 17 9) (by decide +kernel)

private theorem sector0placement0aabaaababaabaab_excluded : Excluded (pack [98] [266] [98, 266] [161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 4 sector0placement0aabaaababaabaaba_excluded sector0placement0aabaaababaabaabb_excluded

private theorem sector0placement0aabaaababaabaa_excluded : Excluded (pack [98] [266] [98, 140, 266] [161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 1 sector0placement0aabaaababaabaaa_excluded sector0placement0aabaaababaabaab_excluded

private theorem sector0placement0aabaaababaabab_excluded : Excluded (pack [98] [266] [84] [161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 0 (.split 5 1 (.split 4 5 (.split 4 7 (.split 5 5 (.split 5 6 (.split 4 1 (.split 5 0 (.double 8 11 16 17 16 17 11) (.double 5 13 15 9 16 9 12)) (.split 5 0 (.double 5 10 14 12 16 9 12) (.double 5 10 13 12 16 9 16))) (.double 7 13 14 17 14 17 13)) (.double 5 12 16 17 16 17 12)) (.double 6 10 15 17 15 17 10)) (.double 5 9 16 17 16 17 9)) (.double 6 11 15 17 15 17 11)) (.double 7 8 14 17 14 17 8)) (by decide +kernel)

private theorem sector0placement0aabaaababaaba_excluded : Excluded (pack [98] [266] [84, 98, 140, 266] [161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 4 sector0placement0aabaaababaabaa_excluded sector0placement0aabaaababaabab_excluded

private theorem sector0placement0aabaaababaabbaa_excluded : Excluded (pack [98] [266] [161, 273] [161] [84, 98, 161, 273] [84, 98, 161, 273]) :=
  verify_sound (cert := .split 2 4 (.split 4 1 (.split 4 8 (.split 5 2 (.split 5 7 (.split 4 0 (.split 5 0 (.double 5 10 13 12 14 9 14) (.double 5 10 15 12 14 9 12)) (.split 5 0 (.double 5 13 16 9 14 9 12) (.double 8 11 14 17 14 17 11))) (.double 7 13 15 17 15 17 13)) (.double 6 11 16 17 16 17 11)) (.double 6 10 16 17 16 17 10)) (.double 7 8 15 17 15 17 8)) (.split 4 2 (.split 4 7 (.split 5 1 (.split 5 8 (.split 4 0 (.split 5 0 (.double 5 10 13 12 14 9 14) (.double 5 10 16 12 14 9 12)) (.split 5 0 (.double 5 13 15 9 14 9 12) (.double 8 11 14 17 14 17 11))) (.double 7 13 16 17 16 17 13)) (.double 6 11 15 17 15 17 11)) (.double 6 10 15 17 15 17 10)) (.double 7 8 16 17 16 17 8))) (by decide +kernel)

private theorem sector0placement0aabaaababaabbab_excluded : Excluded (pack [98] [266] [161, 273] [161] [84, 98, 161, 273] [140, 266]) :=
  verify_sound (cert := .double 5 12 14 17 14 17 12) (by decide +kernel)

private theorem sector0placement0aabaaababaabba_excluded : Excluded (pack [98] [266] [161, 273] [161] [84, 98, 161, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 3 sector0placement0aabaaababaabbaa_excluded sector0placement0aabaaababaabbab_excluded

private theorem sector0placement0aabaaababaabbb_excluded : Excluded (pack [98] [266] [161, 273] [161] [140, 266] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 9 14 17 14 17 9) (by decide +kernel)

private theorem sector0placement0aabaaababaabb_excluded : Excluded (pack [98] [266] [161, 273] [161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 3 sector0placement0aabaaababaabba_excluded sector0placement0aabaaababaabbb_excluded

private theorem sector0placement0aabaaababaab_excluded : Excluded (pack [98] [266] [84, 98, 140, 161, 266, 273] [161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector0placement0aabaaababaaba_excluded sector0placement0aabaaababaabb_excluded

private theorem sector0placement0aabaaababaa_excluded : Excluded (pack [98] [266] [84, 98, 140, 161, 266, 273] [161, 266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 0 sector0placement0aabaaababaaa_excluded sector0placement0aabaaababaab_excluded

private theorem sector0placement0aabaaababab_excluded : Excluded (pack [98] [266] [84, 98, 140, 161, 266, 273] [98] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 6 10 11 17 11 17 10) (by decide +kernel)

private theorem sector0placement0aabaaababa_excluded : Excluded (pack [98] [266] [84, 98, 140, 161, 266, 273] [98, 161, 266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 6 sector0placement0aabaaababaa_excluded sector0placement0aabaaababab_excluded

private theorem sector0placement0aabaaababb_excluded : Excluded (pack [98] [266] [84, 98, 140, 161, 266, 273] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 7 8 13 17 13 17 8) (by decide +kernel)

private theorem sector0placement0aabaaabab_excluded : Excluded (pack [98] [266] [84, 98, 140, 161, 266, 273] [98, 140, 161, 266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 2 sector0placement0aabaaababa_excluded sector0placement0aabaaababb_excluded

private theorem sector0placement0aabaaaba_excluded : Excluded (pack [98] [98, 266] [84, 98, 140, 161, 266, 273] [98, 140, 161, 266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 1 3 sector0placement0aabaaabaa_excluded sector0placement0aabaaabab_excluded

private theorem sector0placement0aabaaabb_excluded : Excluded (pack [98] [98, 266] [84, 98, 140, 161, 266, 273] [84, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 9 12 17 12 17 9) (by decide +kernel)

private theorem sector0placement0aabaaab_excluded : Excluded (pack [98] [98, 266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 4 sector0placement0aabaaaba_excluded sector0placement0aabaaabb_excluded

private theorem sector0placement0aabaaa_excluded : Excluded (pack [98] [98, 140, 266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 1 1 sector0placement0aabaaaa_excluded sector0placement0aabaaab_excluded

private theorem sector0placement0aabaabaaaaaaa_excluded : Excluded (pack [98] [84] [140] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 1 (.split 5 1 (.split 4 5 (.split 4 6 (.split 5 3 (.split 5 8 (.split 4 0 (.split 5 0 (.double 5 8 14 13 16 9 13) (.double 5 8 12 13 16 9 16)) (.split 5 0 (.double 8 13 14 17 14 17 13) (.double 5 12 15 9 16 9 13))) (.double 5 13 16 17 16 17 13)) (.double 6 12 14 17 14 17 12)) (.double 6 10 14 17 14 17 10)) (.double 5 9 16 17 16 17 9)) (.double 7 11 15 17 15 17 11)) (.double 7 8 15 17 15 17 8)) (by decide +kernel)

private theorem sector0placement0aabaabaaaaaabaa_excluded : Excluded (pack [98] [84] [98, 266] [84] [98, 140, 161, 266] [84, 98, 266, 273]) :=
  verify_sound (cert := .split 2 3 (.split 4 0 (.split 4 8 (.split 5 0 (.split 5 5 (.split 4 1 (.split 5 1 (.double 5 12 14 9 15 9 13) (.double 8 13 16 17 16 17 13)) (.split 5 1 (.double 5 8 12 13 15 9 15) (.double 5 8 16 13 15 9 13))) (.double 6 12 16 17 16 17 12)) (.double 7 11 14 17 14 17 11)) (.double 6 10 16 17 16 17 10)) (.double 7 8 14 17 14 17 8)) (.split 4 2 (.split 4 6 (.split 5 2 (.split 5 3 (.split 4 0 (.split 5 0 (.double 5 8 14 13 15 9 13) (.double 5 8 12 13 15 9 15)) (.split 5 0 (.double 8 13 14 17 14 17 13) (.double 5 12 16 9 15 9 13))) (.double 6 12 14 17 14 17 12)) (.double 7 11 16 17 16 17 11)) (.double 6 10 14 17 14 17 10)) (.double 7 8 16 17 16 17 8))) (by decide +kernel)

private theorem sector0placement0aabaabaaaaaabab_excluded : Excluded (pack [98] [84] [98, 266] [84] [98, 140, 161, 266] [140, 161]) :=
  verify_sound (cert := .double 5 13 15 17 15 17 13) (by decide +kernel)

private theorem sector0placement0aabaabaaaaaaba_excluded : Excluded (pack [98] [84] [98, 266] [84] [98, 140, 161, 266] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 7 sector0placement0aabaabaaaaaabaa_excluded sector0placement0aabaabaaaaaabab_excluded

private theorem sector0placement0aabaabaaaaaabb_excluded : Excluded (pack [98] [84] [98, 266] [84] [84, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 9 15 17 15 17 9) (by decide +kernel)

private theorem sector0placement0aabaabaaaaaab_excluded : Excluded (pack [98] [84] [98, 266] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 4 sector0placement0aabaabaaaaaaba_excluded sector0placement0aabaabaaaaaabb_excluded

private theorem sector0placement0aabaabaaaaaa_excluded : Excluded (pack [98] [84] [98, 140, 266] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 1 sector0placement0aabaabaaaaaaa_excluded sector0placement0aabaabaaaaaab_excluded

private theorem sector0placement0aabaabaaaaab_excluded : Excluded (pack [98] [84] [84] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 0 (.split 5 0 (.split 4 5 (.split 4 7 (.split 5 4 (.split 5 8 (.split 4 1 (.split 5 1 (.double 5 8 15 13 16 9 13) (.double 5 8 12 13 16 9 16)) (.split 5 1 (.double 8 13 15 17 15 17 13) (.double 5 12 14 9 16 9 13))) (.double 5 13 16 17 16 17 13)) (.double 6 12 15 17 15 17 12)) (.double 6 10 15 17 15 17 10)) (.double 5 9 16 17 16 17 9)) (.double 7 11 14 17 14 17 11)) (.double 7 8 14 17 14 17 8)) (by decide +kernel)

private theorem sector0placement0aabaabaaaaa_excluded : Excluded (pack [98] [84] [84, 98, 140, 266] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 4 sector0placement0aabaabaaaaaa_excluded sector0placement0aabaabaaaaab_excluded

private theorem sector0placement0aabaabaaaabaa_excluded : Excluded (pack [98] [84] [161, 273] [84] [84, 98, 161, 273] [140, 161, 266, 273]) :=
  verify_sound (cert := .split 2 4 (.split 4 1 (.split 4 8 (.split 5 1 (.split 5 5 (.split 4 0 (.split 5 0 (.double 5 12 15 9 14 9 13) (.double 8 13 16 17 16 17 13)) (.split 5 0 (.double 5 8 12 13 14 9 14) (.double 5 8 16 13 14 9 13))) (.double 6 12 16 17 16 17 12)) (.double 7 11 15 17 15 17 11)) (.double 6 10 16 17 16 17 10)) (.double 7 8 15 17 15 17 8)) (.split 4 2 (.split 4 7 (.split 5 2 (.split 5 4 (.split 4 0 (.split 5 0 (.double 5 12 16 9 14 9 13) (.double 8 13 15 17 15 17 13)) (.split 5 0 (.double 5 8 12 13 14 9 14) (.double 5 8 15 13 14 9 13))) (.double 6 12 15 17 15 17 12)) (.double 7 11 16 17 16 17 11)) (.double 6 10 15 17 15 17 10)) (.double 7 8 16 17 16 17 8))) (by decide +kernel)

private theorem sector0placement0aabaabaaaabab_excluded : Excluded (pack [98] [84] [161, 273] [84] [84, 98, 161, 273] [84, 98]) :=
  verify_sound (cert := .double 5 13 14 17 14 17 13) (by decide +kernel)

private theorem sector0placement0aabaabaaaaba_excluded : Excluded (pack [98] [84] [161, 273] [84] [84, 98, 161, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 6 sector0placement0aabaabaaaabaa_excluded sector0placement0aabaabaaaabab_excluded

private theorem sector0placement0aabaabaaaabb_excluded : Excluded (pack [98] [84] [161, 273] [84] [140, 266] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 9 14 17 14 17 9) (by decide +kernel)

private theorem sector0placement0aabaabaaaab_excluded : Excluded (pack [98] [84] [161, 273] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 3 sector0placement0aabaabaaaaba_excluded sector0placement0aabaabaaaabb_excluded

private theorem sector0placement0aabaabaaaa_excluded : Excluded (pack [98] [84] [84, 98, 140, 161, 266, 273] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector0placement0aabaabaaaaa_excluded sector0placement0aabaabaaaab_excluded

private theorem sector0placement0aabaabaaabaaa_excluded : Excluded (pack [98] [84] [140] [266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 1 (.split 5 1 (.split 4 5 (.split 4 6 (.split 5 3 (.split 5 8 (.split 4 0 (.split 5 0 (.double 5 11 14 9 16 9 13) (.double 8 12 16 17 16 17 12)) (.split 5 0 (.double 5 10 11 13 16 9 16) (.double 5 10 15 13 16 9 13))) (.double 5 13 16 17 16 17 13)) (.double 6 12 14 17 14 17 12)) (.double 6 10 14 17 14 17 10)) (.double 5 9 16 17 16 17 9)) (.double 7 11 15 17 15 17 11)) (.double 7 8 15 17 15 17 8)) (by decide +kernel)

private theorem sector0placement0aabaabaaabaabaa_excluded : Excluded (pack [98] [84] [98, 266] [266] [98, 140, 161, 266] [84, 98, 266, 273]) :=
  verify_sound (cert := .split 2 3 (.split 4 0 (.split 4 8 (.split 5 0 (.split 5 5 (.split 4 1 (.split 5 1 (.double 5 10 14 13 15 9 13) (.double 5 10 11 13 15 9 15)) (.split 5 1 (.double 8 12 15 17 15 17 12) (.double 5 11 16 9 15 9 13))) (.double 6 12 16 17 16 17 12)) (.double 7 11 14 17 14 17 11)) (.double 6 10 16 17 16 17 10)) (.double 7 8 14 17 14 17 8)) (.split 4 2 (.split 4 6 (.split 5 2 (.split 5 3 (.split 4 0 (.split 5 0 (.double 5 11 14 9 15 9 13) (.double 8 12 15 17 15 17 12)) (.split 5 0 (.double 5 10 11 13 15 9 15) (.double 5 10 16 13 15 9 13))) (.double 6 12 14 17 14 17 12)) (.double 7 11 16 17 16 17 11)) (.double 6 10 14 17 14 17 10)) (.double 7 8 16 17 16 17 8))) (by decide +kernel)

private theorem sector0placement0aabaabaaabaabab_excluded : Excluded (pack [98] [84] [98, 266] [266] [98, 140, 161, 266] [140, 161]) :=
  verify_sound (cert := .double 5 13 15 17 15 17 13) (by decide +kernel)

private theorem sector0placement0aabaabaaabaaba_excluded : Excluded (pack [98] [84] [98, 266] [266] [98, 140, 161, 266] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 7 sector0placement0aabaabaaabaabaa_excluded sector0placement0aabaabaaabaabab_excluded

private theorem sector0placement0aabaabaaabaabb_excluded : Excluded (pack [98] [84] [98, 266] [266] [84, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 9 15 17 15 17 9) (by decide +kernel)

private theorem sector0placement0aabaabaaabaab_excluded : Excluded (pack [98] [84] [98, 266] [266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 4 sector0placement0aabaabaaabaaba_excluded sector0placement0aabaabaaabaabb_excluded

private theorem sector0placement0aabaabaaabaa_excluded : Excluded (pack [98] [84] [98, 140, 266] [266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 1 sector0placement0aabaabaaabaaa_excluded sector0placement0aabaabaaabaab_excluded

private theorem sector0placement0aabaabaaabab_excluded : Excluded (pack [98] [84] [84] [266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 0 (.split 5 0 (.split 4 5 (.split 4 7 (.split 5 4 (.split 5 8 (.split 4 1 (.split 5 1 (.double 5 11 15 9 16 9 13) (.double 8 12 16 17 16 17 12)) (.split 5 1 (.double 5 10 11 13 16 9 16) (.double 5 10 14 13 16 9 13))) (.double 5 13 16 17 16 17 13)) (.double 6 12 15 17 15 17 12)) (.double 6 10 15 17 15 17 10)) (.double 5 9 16 17 16 17 9)) (.double 7 11 14 17 14 17 11)) (.double 7 8 14 17 14 17 8)) (by decide +kernel)

private theorem sector0placement0aabaabaaaba_excluded : Excluded (pack [98] [84] [84, 98, 140, 266] [266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 4 sector0placement0aabaabaaabaa_excluded sector0placement0aabaabaaabab_excluded

private theorem sector0placement0aabaabaaabbaa_excluded : Excluded (pack [98] [84] [161, 273] [266] [84, 98, 161, 273] [140, 161, 266, 273]) :=
  verify_sound (cert := .split 2 4 (.split 4 1 (.split 4 8 (.split 5 1 (.split 5 5 (.split 4 0 (.split 5 0 (.double 5 10 15 13 14 9 13) (.double 5 10 11 13 14 9 14)) (.split 5 0 (.double 8 12 14 17 14 17 12) (.double 5 11 16 9 14 9 13))) (.double 6 12 16 17 16 17 12)) (.double 7 11 15 17 15 17 11)) (.double 6 10 16 17 16 17 10)) (.double 7 8 15 17 15 17 8)) (.split 4 2 (.split 4 7 (.split 5 2 (.split 5 4 (.split 4 0 (.split 5 0 (.double 5 10 16 13 14 9 13) (.double 5 10 11 13 14 9 14)) (.split 5 0 (.double 8 12 14 17 14 17 12) (.double 5 11 15 9 14 9 13))) (.double 6 12 15 17 15 17 12)) (.double 7 11 16 17 16 17 11)) (.double 6 10 15 17 15 17 10)) (.double 7 8 16 17 16 17 8))) (by decide +kernel)

private theorem sector0placement0aabaabaaabbab_excluded : Excluded (pack [98] [84] [161, 273] [266] [84, 98, 161, 273] [84, 98]) :=
  verify_sound (cert := .double 5 13 14 17 14 17 13) (by decide +kernel)

private theorem sector0placement0aabaabaaabba_excluded : Excluded (pack [98] [84] [161, 273] [266] [84, 98, 161, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 6 sector0placement0aabaabaaabbaa_excluded sector0placement0aabaabaaabbab_excluded

private theorem sector0placement0aabaabaaabbb_excluded : Excluded (pack [98] [84] [161, 273] [266] [140, 266] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 9 14 17 14 17 9) (by decide +kernel)

private theorem sector0placement0aabaabaaabb_excluded : Excluded (pack [98] [84] [161, 273] [266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 3 sector0placement0aabaabaaabba_excluded sector0placement0aabaabaaabbb_excluded

private theorem sector0placement0aabaabaaab_excluded : Excluded (pack [98] [84] [84, 98, 140, 161, 266, 273] [266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector0placement0aabaabaaaba_excluded sector0placement0aabaabaaabb_excluded

private theorem sector0placement0aabaabaaa_excluded : Excluded (pack [98] [84] [84, 98, 140, 161, 266, 273] [84, 266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 1 sector0placement0aabaabaaaa_excluded sector0placement0aabaabaaab_excluded

private theorem sector0placement0aabaabaab_excluded : Excluded (pack [98] [84] [84, 98, 140, 161, 266, 273] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 6 10 12 17 12 17 10) (by decide +kernel)

private theorem sector0placement0aabaabaa_excluded : Excluded (pack [98] [84] [84, 98, 140, 161, 266, 273] [84, 140, 266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 7 sector0placement0aabaabaaa_excluded sector0placement0aabaabaab_excluded

private theorem sector0placement0aabaabab_excluded : Excluded (pack [98] [84] [84, 98, 140, 161, 266, 273] [98] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 9 13 17 13 17 9) (by decide +kernel)

private theorem sector0placement0aabaaba_excluded : Excluded (pack [98] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 5 sector0placement0aabaabaa_excluded sector0placement0aabaabab_excluded

private theorem sector0placement0aabaabb_excluded : Excluded (pack [98] [84] [84, 98, 140, 161, 266, 273] [161, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 7 8 11 17 11 17 8) (by decide +kernel)

private theorem sector0placement0aabaab_excluded : Excluded (pack [98] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 0 sector0placement0aabaaba_excluded sector0placement0aabaabb_excluded

private theorem sector0placement0aabaa_excluded : Excluded (pack [98] [84, 98, 140, 266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 1 4 sector0placement0aabaaa_excluded sector0placement0aabaab_excluded

private theorem sector0placement0aababaaaaaaaa_excluded : Excluded (pack [98] [161] [140] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 1 (.split 5 2 (.split 4 5 (.split 4 6 (.split 5 4 (.split 5 6 (.split 4 0 (.split 5 0 (.double 8 13 16 17 16 17 13) (.double 5 12 14 9 16 9 11)) (.split 5 0 (.double 5 10 15 11 16 9 11) (.double 5 10 12 11 16 9 16))) (.double 6 13 14 17 14 17 13)) (.double 7 12 15 17 15 17 12)) (.double 6 10 14 17 14 17 10)) (.double 5 9 16 17 16 17 9)) (.double 5 11 16 17 16 17 11)) (.double 7 8 15 17 15 17 8)) (by decide +kernel)

private theorem sector0placement0aababaaaaaaabaa_excluded : Excluded (pack [98] [161] [98, 266] [84] [98, 140, 161, 266] [84, 140, 161, 273]) :=
  verify_sound (cert := .split 2 3 (.split 4 0 (.split 4 8 (.split 5 3 (.split 5 8 (.split 4 1 (.split 5 0 (.double 5 10 12 11 15 9 15) (.double 5 10 14 11 15 9 11)) (.split 5 0 (.double 5 12 16 9 15 9 11) (.double 8 13 15 17 15 17 13))) (.double 6 13 16 17 16 17 13)) (.double 7 12 14 17 14 17 12)) (.double 6 10 16 17 16 17 10)) (.double 7 8 14 17 14 17 8)) (.split 4 2 (.split 4 6 (.split 5 5 (.split 5 6 (.split 4 0 (.split 5 0 (.double 8 13 15 17 15 17 13) (.double 5 12 14 9 15 9 11)) (.split 5 0 (.double 5 10 16 11 15 9 11) (.double 5 10 12 11 15 9 15))) (.double 6 13 14 17 14 17 13)) (.double 7 12 16 17 16 17 12)) (.double 6 10 14 17 14 17 10)) (.double 7 8 16 17 16 17 8))) (by decide +kernel)

private theorem sector0placement0aababaaaaaaabab_excluded : Excluded (pack [98] [161] [98, 266] [84] [98, 140, 161, 266] [98, 266]) :=
  verify_sound (cert := .double 5 11 15 17 15 17 11) (by decide +kernel)

private theorem sector0placement0aababaaaaaaaba_excluded : Excluded (pack [98] [161] [98, 266] [84] [98, 140, 161, 266] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 1 sector0placement0aababaaaaaaabaa_excluded sector0placement0aababaaaaaaabab_excluded

private theorem sector0placement0aababaaaaaaabb_excluded : Excluded (pack [98] [161] [98, 266] [84] [84, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 9 15 17 15 17 9) (by decide +kernel)

private theorem sector0placement0aababaaaaaaab_excluded : Excluded (pack [98] [161] [98, 266] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 4 sector0placement0aababaaaaaaaba_excluded sector0placement0aababaaaaaaabb_excluded

private theorem sector0placement0aababaaaaaaa_excluded : Excluded (pack [98] [161] [98, 140, 266] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 1 sector0placement0aababaaaaaaaa_excluded sector0placement0aababaaaaaaab_excluded

private theorem sector0placement0aababaaaaaab_excluded : Excluded (pack [98] [161] [84] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 0 (.split 5 2 (.split 4 5 (.split 4 7 (.split 5 3 (.split 5 7 (.split 4 1 (.split 5 0 (.double 5 12 15 9 16 9 11) (.double 8 13 16 17 16 17 13)) (.split 5 0 (.double 5 10 12 11 16 9 16) (.double 5 10 14 11 16 9 11))) (.double 6 13 15 17 15 17 13)) (.double 7 12 14 17 14 17 12)) (.double 6 10 15 17 15 17 10)) (.double 5 9 16 17 16 17 9)) (.double 5 11 16 17 16 17 11)) (.double 7 8 14 17 14 17 8)) (by decide +kernel)

private theorem sector0placement0aababaaaaaa_excluded : Excluded (pack [98] [161] [84, 98, 140, 266] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 4 sector0placement0aababaaaaaaa_excluded sector0placement0aababaaaaaab_excluded

private theorem sector0placement0aababaaaaabaa_excluded : Excluded (pack [98] [161] [161, 273] [84] [84, 98, 161, 273] [84, 98, 140, 266]) :=
  verify_sound (cert := .split 2 4 (.split 4 1 (.split 4 8 (.split 5 4 (.split 5 8 (.split 4 0 (.split 5 1 (.double 5 10 12 11 14 9 14) (.double 5 10 15 11 14 9 11)) (.split 5 1 (.double 5 12 16 9 14 9 11) (.double 8 13 14 17 14 17 13))) (.double 6 13 16 17 16 17 13)) (.double 7 12 15 17 15 17 12)) (.double 6 10 16 17 16 17 10)) (.double 7 8 15 17 15 17 8)) (.split 4 2 (.split 4 7 (.split 5 5 (.split 5 7 (.split 4 0 (.split 5 1 (.double 5 10 16 11 14 9 11) (.double 5 10 12 11 14 9 14)) (.split 5 1 (.double 8 13 14 17 14 17 13) (.double 5 12 15 9 14 9 11))) (.double 6 13 15 17 15 17 13)) (.double 7 12 16 17 16 17 12)) (.double 6 10 15 17 15 17 10)) (.double 7 8 16 17 16 17 8))) (by decide +kernel)

private theorem sector0placement0aababaaaaabab_excluded : Excluded (pack [98] [161] [161, 273] [84] [84, 98, 161, 273] [161, 273]) :=
  verify_sound (cert := .double 5 11 14 17 14 17 11) (by decide +kernel)

private theorem sector0placement0aababaaaaaba_excluded : Excluded (pack [98] [161] [161, 273] [84] [84, 98, 161, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 0 sector0placement0aababaaaaabaa_excluded sector0placement0aababaaaaabab_excluded

private theorem sector0placement0aababaaaaabb_excluded : Excluded (pack [98] [161] [161, 273] [84] [140, 266] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 9 14 17 14 17 9) (by decide +kernel)

private theorem sector0placement0aababaaaaab_excluded : Excluded (pack [98] [161] [161, 273] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 3 sector0placement0aababaaaaaba_excluded sector0placement0aababaaaaabb_excluded

private theorem sector0placement0aababaaaaa_excluded : Excluded (pack [98] [161] [84, 98, 140, 161, 266, 273] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector0placement0aababaaaaaa_excluded sector0placement0aababaaaaab_excluded

private theorem sector0placement0aababaaaabaaa_excluded : Excluded (pack [98] [161] [140] [161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 1 (.split 5 2 (.split 4 5 (.split 4 6 (.split 5 4 (.split 5 6 (.split 4 0 (.split 5 0 (.double 5 8 13 11 16 9 16) (.double 5 8 14 11 16 9 11)) (.split 5 0 (.double 5 13 15 9 16 9 11) (.double 8 11 14 17 14 17 11))) (.double 6 13 14 17 14 17 13)) (.double 7 12 15 17 15 17 12)) (.double 6 10 14 17 14 17 10)) (.double 5 9 16 17 16 17 9)) (.double 5 11 16 17 16 17 11)) (.double 7 8 15 17 15 17 8)) (by decide +kernel)

private theorem sector0placement0aababaaaabaabaa_excluded : Excluded (pack [98] [161] [98, 266] [161] [98, 140, 161, 266] [84, 140, 161, 273]) :=
  verify_sound (cert := .split 2 3 (.split 4 0 (.split 4 8 (.split 5 3 (.split 5 8 (.split 4 1 (.split 5 0 (.double 8 11 16 17 16 17 11) (.double 5 13 14 9 15 9 11)) (.split 5 0 (.double 5 8 16 11 15 9 11) (.double 5 8 13 11 15 9 15))) (.double 6 13 16 17 16 17 13)) (.double 7 12 14 17 14 17 12)) (.double 6 10 16 17 16 17 10)) (.double 7 8 14 17 14 17 8)) (.split 4 2 (.split 4 6 (.split 5 5 (.split 5 6 (.split 4 0 (.split 5 0 (.double 5 8 13 11 15 9 15) (.double 5 8 14 11 15 9 11)) (.split 5 0 (.double 5 13 16 9 15 9 11) (.double 8 11 14 17 14 17 11))) (.double 6 13 14 17 14 17 13)) (.double 7 12 16 17 16 17 12)) (.double 6 10 14 17 14 17 10)) (.double 7 8 16 17 16 17 8))) (by decide +kernel)

private theorem sector0placement0aababaaaabaabab_excluded : Excluded (pack [98] [161] [98, 266] [161] [98, 140, 161, 266] [98, 266]) :=
  verify_sound (cert := .double 5 11 15 17 15 17 11) (by decide +kernel)

private theorem sector0placement0aababaaaabaaba_excluded : Excluded (pack [98] [161] [98, 266] [161] [98, 140, 161, 266] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 1 sector0placement0aababaaaabaabaa_excluded sector0placement0aababaaaabaabab_excluded

private theorem sector0placement0aababaaaabaabb_excluded : Excluded (pack [98] [161] [98, 266] [161] [84, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 9 15 17 15 17 9) (by decide +kernel)

private theorem sector0placement0aababaaaabaab_excluded : Excluded (pack [98] [161] [98, 266] [161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 4 sector0placement0aababaaaabaaba_excluded sector0placement0aababaaaabaabb_excluded

private theorem sector0placement0aababaaaabaa_excluded : Excluded (pack [98] [161] [98, 140, 266] [161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 1 sector0placement0aababaaaabaaa_excluded sector0placement0aababaaaabaab_excluded

private theorem sector0placement0aababaaaabab_excluded : Excluded (pack [98] [161] [84] [161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 0 (.split 5 2 (.split 4 5 (.split 4 7 (.split 5 3 (.split 5 7 (.split 4 1 (.split 5 0 (.double 5 8 15 11 16 9 11) (.double 5 8 13 11 16 9 16)) (.split 5 0 (.double 8 11 15 17 15 17 11) (.double 5 13 14 9 16 9 11))) (.double 6 13 15 17 15 17 13)) (.double 7 12 14 17 14 17 12)) (.double 6 10 15 17 15 17 10)) (.double 5 9 16 17 16 17 9)) (.double 5 11 16 17 16 17 11)) (.double 7 8 14 17 14 17 8)) (by decide +kernel)

private theorem sector0placement0aababaaaaba_excluded : Excluded (pack [98] [161] [84, 98, 140, 266] [161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 4 sector0placement0aababaaaabaa_excluded sector0placement0aababaaaabab_excluded

private theorem sector0placement0aababaaaabbaa_excluded : Excluded (pack [98] [161] [161, 273] [161] [84, 98, 161, 273] [84, 98, 140, 266]) :=
  verify_sound (cert := .split 2 4 (.split 4 1 (.split 4 8 (.split 5 4 (.split 5 8 (.split 4 0 (.split 5 1 (.double 8 11 16 17 16 17 11) (.double 5 13 15 9 14 9 11)) (.split 5 1 (.double 5 8 16 11 14 9 11) (.double 5 8 13 11 14 9 14))) (.double 6 13 16 17 16 17 13)) (.double 7 12 15 17 15 17 12)) (.double 6 10 16 17 16 17 10)) (.double 7 8 15 17 15 17 8)) (.split 4 2 (.split 4 7 (.split 5 5 (.split 5 7 (.split 4 0 (.split 5 1 (.double 5 13 16 9 14 9 11) (.double 8 11 15 17 15 17 11)) (.split 5 1 (.double 5 8 13 11 14 9 14) (.double 5 8 15 11 14 9 11))) (.double 6 13 15 17 15 17 13)) (.double 7 12 16 17 16 17 12)) (.double 6 10 15 17 15 17 10)) (.double 7 8 16 17 16 17 8))) (by decide +kernel)

private theorem sector0placement0aababaaaabbab_excluded : Excluded (pack [98] [161] [161, 273] [161] [84, 98, 161, 273] [161, 273]) :=
  verify_sound (cert := .double 5 11 14 17 14 17 11) (by decide +kernel)

private theorem sector0placement0aababaaaabba_excluded : Excluded (pack [98] [161] [161, 273] [161] [84, 98, 161, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 0 sector0placement0aababaaaabbaa_excluded sector0placement0aababaaaabbab_excluded

private theorem sector0placement0aababaaaabbb_excluded : Excluded (pack [98] [161] [161, 273] [161] [140, 266] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 9 14 17 14 17 9) (by decide +kernel)

private theorem sector0placement0aababaaaabb_excluded : Excluded (pack [98] [161] [161, 273] [161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 3 sector0placement0aababaaaabba_excluded sector0placement0aababaaaabbb_excluded

private theorem sector0placement0aababaaaab_excluded : Excluded (pack [98] [161] [84, 98, 140, 161, 266, 273] [161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector0placement0aababaaaaba_excluded sector0placement0aababaaaabb_excluded

private theorem sector0placement0aababaaaa_excluded : Excluded (pack [98] [161] [84, 98, 140, 161, 266, 273] [84, 161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 0 sector0placement0aababaaaaa_excluded sector0placement0aababaaaab_excluded

private theorem sector0placement0aababaaab_excluded : Excluded (pack [98] [161] [84, 98, 140, 161, 266, 273] [273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 6 10 13 17 13 17 10) (by decide +kernel)

private theorem sector0placement0aababaaa_excluded : Excluded (pack [98] [161] [84, 98, 140, 161, 266, 273] [84, 161, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 8 sector0placement0aababaaaa_excluded sector0placement0aababaaab_excluded

private theorem sector0placement0aababaab_excluded : Excluded (pack [98] [161] [84, 98, 140, 161, 266, 273] [98] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 7 8 12 17 12 17 8) (by decide +kernel)

private theorem sector0placement0aababaa_excluded : Excluded (pack [98] [161] [84, 98, 140, 161, 266, 273] [84, 98, 161, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 1 sector0placement0aababaaa_excluded sector0placement0aababaab_excluded

private theorem sector0placement0aabababaaaaaa_excluded : Excluded (pack [98] [273] [140] [98] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 1 (.split 5 2 (.split 4 5 (.split 4 6 (.split 5 3 (.split 5 7 (.split 4 0 (.split 5 0 (.double 8 12 16 17 16 17 12) (.double 5 13 14 9 16 9 11)) (.split 5 0 (.double 5 10 15 11 16 9 11) (.double 5 10 13 11 16 9 16))) (.double 7 13 15 17 15 17 13)) (.double 6 12 14 17 14 17 12)) (.double 6 10 14 17 14 17 10)) (.double 5 9 16 17 16 17 9)) (.double 5 11 16 17 16 17 11)) (.double 7 8 15 17 15 17 8)) (by decide +kernel)

private theorem sector0placement0aabababaaaaabaa_excluded : Excluded (pack [98] [273] [98, 266] [98] [98, 140, 161, 266] [84, 140, 161, 273]) :=
  verify_sound (cert := .split 2 3 (.split 4 0 (.split 4 8 (.split 5 5 (.split 5 6 (.split 4 1 (.split 5 0 (.double 5 10 13 11 15 9 15) (.double 5 10 14 11 15 9 11)) (.split 5 0 (.double 5 13 16 9 15 9 11) (.double 8 12 15 17 15 17 12))) (.double 7 13 14 17 14 17 13)) (.double 6 12 16 17 16 17 12)) (.double 6 10 16 17 16 17 10)) (.double 7 8 14 17 14 17 8)) (.split 4 2 (.split 4 6 (.split 5 3 (.split 5 8 (.split 4 0 (.split 5 0 (.double 8 12 15 17 15 17 12) (.double 5 13 14 9 15 9 11)) (.split 5 0 (.double 5 10 16 11 15 9 11) (.double 5 10 13 11 15 9 15))) (.double 7 13 16 17 16 17 13)) (.double 6 12 14 17 14 17 12)) (.double 6 10 14 17 14 17 10)) (.double 7 8 16 17 16 17 8))) (by decide +kernel)

private theorem sector0placement0aabababaaaaabab_excluded : Excluded (pack [98] [273] [98, 266] [98] [98, 140, 161, 266] [98, 266]) :=
  verify_sound (cert := .double 5 11 15 17 15 17 11) (by decide +kernel)

private theorem sector0placement0aabababaaaaaba_excluded : Excluded (pack [98] [273] [98, 266] [98] [98, 140, 161, 266] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 1 sector0placement0aabababaaaaabaa_excluded sector0placement0aabababaaaaabab_excluded

private theorem sector0placement0aabababaaaaabb_excluded : Excluded (pack [98] [273] [98, 266] [98] [84, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 9 15 17 15 17 9) (by decide +kernel)

private theorem sector0placement0aabababaaaaab_excluded : Excluded (pack [98] [273] [98, 266] [98] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 4 sector0placement0aabababaaaaaba_excluded sector0placement0aabababaaaaabb_excluded

private theorem sector0placement0aabababaaaaa_excluded : Excluded (pack [98] [273] [98, 140, 266] [98] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 1 sector0placement0aabababaaaaaa_excluded sector0placement0aabababaaaaab_excluded

private theorem sector0placement0aabababaaaab_excluded : Excluded (pack [98] [273] [84] [98] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 0 (.split 5 2 (.split 4 5 (.split 4 7 (.split 5 4 (.split 5 6 (.split 4 1 (.split 5 0 (.double 5 13 15 9 16 9 11) (.double 8 12 16 17 16 17 12)) (.split 5 0 (.double 5 10 13 11 16 9 16) (.double 5 10 14 11 16 9 11))) (.double 7 13 14 17 14 17 13)) (.double 6 12 15 17 15 17 12)) (.double 6 10 15 17 15 17 10)) (.double 5 9 16 17 16 17 9)) (.double 5 11 16 17 16 17 11)) (.double 7 8 14 17 14 17 8)) (by decide +kernel)

private theorem sector0placement0aabababaaaa_excluded : Excluded (pack [98] [273] [84, 98, 140, 266] [98] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 4 sector0placement0aabababaaaaa_excluded sector0placement0aabababaaaab_excluded

private theorem sector0placement0aabababaaabaa_excluded : Excluded (pack [98] [273] [161, 273] [98] [84, 98, 161, 273] [84, 98, 140, 266]) :=
  verify_sound (cert := .split 2 4 (.split 4 1 (.split 4 8 (.split 5 5 (.split 5 7 (.split 4 0 (.split 5 1 (.double 5 10 13 11 14 9 14) (.double 5 10 15 11 14 9 11)) (.split 5 1 (.double 5 13 16 9 14 9 11) (.double 8 12 14 17 14 17 12))) (.double 7 13 15 17 15 17 13)) (.double 6 12 16 17 16 17 12)) (.double 6 10 16 17 16 17 10)) (.double 7 8 15 17 15 17 8)) (.split 4 2 (.split 4 7 (.split 5 4 (.split 5 8 (.split 4 0 (.split 5 1 (.double 5 10 16 11 14 9 11) (.double 5 10 13 11 14 9 14)) (.split 5 1 (.double 8 12 14 17 14 17 12) (.double 5 13 15 9 14 9 11))) (.double 7 13 16 17 16 17 13)) (.double 6 12 15 17 15 17 12)) (.double 6 10 15 17 15 17 10)) (.double 7 8 16 17 16 17 8))) (by decide +kernel)

private theorem sector0placement0aabababaaabab_excluded : Excluded (pack [98] [273] [161, 273] [98] [84, 98, 161, 273] [161, 273]) :=
  verify_sound (cert := .double 5 11 14 17 14 17 11) (by decide +kernel)

private theorem sector0placement0aabababaaaba_excluded : Excluded (pack [98] [273] [161, 273] [98] [84, 98, 161, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 0 sector0placement0aabababaaabaa_excluded sector0placement0aabababaaabab_excluded

private theorem sector0placement0aabababaaabb_excluded : Excluded (pack [98] [273] [161, 273] [98] [140, 266] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 9 14 17 14 17 9) (by decide +kernel)

private theorem sector0placement0aabababaaab_excluded : Excluded (pack [98] [273] [161, 273] [98] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 3 sector0placement0aabababaaaba_excluded sector0placement0aabababaaabb_excluded

private theorem sector0placement0aabababaaa_excluded : Excluded (pack [98] [273] [84, 98, 140, 161, 266, 273] [98] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector0placement0aabababaaaa_excluded sector0placement0aabababaaab_excluded

private theorem sector0placement0aabababaabaaa_excluded : Excluded (pack [98] [273] [140] [273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 1 (.split 5 2 (.split 4 5 (.split 4 6 (.split 5 3 (.split 5 7 (.split 4 0 (.split 5 0 (.double 5 8 12 11 16 9 16) (.double 5 8 14 11 16 9 11)) (.split 5 0 (.double 5 12 15 9 16 9 11) (.double 8 11 14 17 14 17 11))) (.double 7 13 15 17 15 17 13)) (.double 6 12 14 17 14 17 12)) (.double 6 10 14 17 14 17 10)) (.double 5 9 16 17 16 17 9)) (.double 5 11 16 17 16 17 11)) (.double 7 8 15 17 15 17 8)) (by decide +kernel)

private theorem sector0placement0aabababaabaabaa_excluded : Excluded (pack [98] [273] [98, 266] [273] [98, 140, 161, 266] [84, 140, 161, 273]) :=
  verify_sound (cert := .split 2 3 (.split 4 0 (.split 4 8 (.split 5 5 (.split 5 6 (.split 4 1 (.split 5 0 (.double 8 11 16 17 16 17 11) (.double 5 12 14 9 15 9 11)) (.split 5 0 (.double 5 8 16 11 15 9 11) (.double 5 8 12 11 15 9 15))) (.double 7 13 14 17 14 17 13)) (.double 6 12 16 17 16 17 12)) (.double 6 10 16 17 16 17 10)) (.double 7 8 14 17 14 17 8)) (.split 4 2 (.split 4 6 (.split 5 3 (.split 5 8 (.split 4 0 (.split 5 0 (.double 5 8 12 11 15 9 15) (.double 5 8 14 11 15 9 11)) (.split 5 0 (.double 5 12 16 9 15 9 11) (.double 8 11 14 17 14 17 11))) (.double 7 13 16 17 16 17 13)) (.double 6 12 14 17 14 17 12)) (.double 6 10 14 17 14 17 10)) (.double 7 8 16 17 16 17 8))) (by decide +kernel)

private theorem sector0placement0aabababaabaabab_excluded : Excluded (pack [98] [273] [98, 266] [273] [98, 140, 161, 266] [98, 266]) :=
  verify_sound (cert := .double 5 11 15 17 15 17 11) (by decide +kernel)

private theorem sector0placement0aabababaabaaba_excluded : Excluded (pack [98] [273] [98, 266] [273] [98, 140, 161, 266] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 1 sector0placement0aabababaabaabaa_excluded sector0placement0aabababaabaabab_excluded

private theorem sector0placement0aabababaabaabb_excluded : Excluded (pack [98] [273] [98, 266] [273] [84, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 9 15 17 15 17 9) (by decide +kernel)

private theorem sector0placement0aabababaabaab_excluded : Excluded (pack [98] [273] [98, 266] [273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 4 sector0placement0aabababaabaaba_excluded sector0placement0aabababaabaabb_excluded

private theorem sector0placement0aabababaabaa_excluded : Excluded (pack [98] [273] [98, 140, 266] [273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 1 sector0placement0aabababaabaaa_excluded sector0placement0aabababaabaab_excluded

private theorem sector0placement0aabababaabab_excluded : Excluded (pack [98] [273] [84] [273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 0 (.split 5 2 (.split 4 5 (.split 4 7 (.split 5 4 (.split 5 6 (.split 4 1 (.split 5 0 (.double 5 8 15 11 16 9 11) (.double 5 8 12 11 16 9 16)) (.split 5 0 (.double 8 11 15 17 15 17 11) (.double 5 12 14 9 16 9 11))) (.double 7 13 14 17 14 17 13)) (.double 6 12 15 17 15 17 12)) (.double 6 10 15 17 15 17 10)) (.double 5 9 16 17 16 17 9)) (.double 5 11 16 17 16 17 11)) (.double 7 8 14 17 14 17 8)) (by decide +kernel)

private theorem sector0placement0aabababaaba_excluded : Excluded (pack [98] [273] [84, 98, 140, 266] [273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 4 sector0placement0aabababaabaa_excluded sector0placement0aabababaabab_excluded

private theorem sector0placement0aabababaabbaa_excluded : Excluded (pack [98] [273] [161, 273] [273] [84, 98, 161, 273] [84, 98, 140, 266]) :=
  verify_sound (cert := .split 2 4 (.split 4 1 (.split 4 8 (.split 5 5 (.split 5 7 (.split 4 0 (.split 5 1 (.double 8 11 16 17 16 17 11) (.double 5 12 15 9 14 9 11)) (.split 5 1 (.double 5 8 16 11 14 9 11) (.double 5 8 12 11 14 9 14))) (.double 7 13 15 17 15 17 13)) (.double 6 12 16 17 16 17 12)) (.double 6 10 16 17 16 17 10)) (.double 7 8 15 17 15 17 8)) (.split 4 2 (.split 4 7 (.split 5 4 (.split 5 8 (.split 4 0 (.split 5 1 (.double 5 12 16 9 14 9 11) (.double 8 11 15 17 15 17 11)) (.split 5 1 (.double 5 8 12 11 14 9 14) (.double 5 8 15 11 14 9 11))) (.double 7 13 16 17 16 17 13)) (.double 6 12 15 17 15 17 12)) (.double 6 10 15 17 15 17 10)) (.double 7 8 16 17 16 17 8))) (by decide +kernel)

private theorem sector0placement0aabababaabbab_excluded : Excluded (pack [98] [273] [161, 273] [273] [84, 98, 161, 273] [161, 273]) :=
  verify_sound (cert := .double 5 11 14 17 14 17 11) (by decide +kernel)

private theorem sector0placement0aabababaabba_excluded : Excluded (pack [98] [273] [161, 273] [273] [84, 98, 161, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 0 sector0placement0aabababaabbaa_excluded sector0placement0aabababaabbab_excluded

private theorem sector0placement0aabababaabbb_excluded : Excluded (pack [98] [273] [161, 273] [273] [140, 266] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 9 14 17 14 17 9) (by decide +kernel)

private theorem sector0placement0aabababaabb_excluded : Excluded (pack [98] [273] [161, 273] [273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 3 sector0placement0aabababaabba_excluded sector0placement0aabababaabbb_excluded

private theorem sector0placement0aabababaab_excluded : Excluded (pack [98] [273] [84, 98, 140, 161, 266, 273] [273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector0placement0aabababaaba_excluded sector0placement0aabababaabb_excluded

private theorem sector0placement0aabababaa_excluded : Excluded (pack [98] [273] [84, 98, 140, 161, 266, 273] [98, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 0 sector0placement0aabababaaa_excluded sector0placement0aabababaab_excluded

private theorem sector0placement0aabababab_excluded : Excluded (pack [98] [273] [84, 98, 140, 161, 266, 273] [161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 6 10 12 17 12 17 10) (by decide +kernel)

private theorem sector0placement0aabababa_excluded : Excluded (pack [98] [273] [84, 98, 140, 161, 266, 273] [98, 161, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 7 sector0placement0aabababaa_excluded sector0placement0aabababab_excluded

private theorem sector0placement0aabababb_excluded : Excluded (pack [98] [273] [84, 98, 140, 161, 266, 273] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 7 8 13 17 13 17 8) (by decide +kernel)

private theorem sector0placement0aababab_excluded : Excluded (pack [98] [273] [84, 98, 140, 161, 266, 273] [84, 98, 161, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 2 sector0placement0aabababa_excluded sector0placement0aabababb_excluded

private theorem sector0placement0aababa_excluded : Excluded (pack [98] [161, 273] [84, 98, 140, 161, 266, 273] [84, 98, 161, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 1 4 sector0placement0aababaa_excluded sector0placement0aababab_excluded

private theorem sector0placement0aababb_excluded : Excluded (pack [98] [161, 273] [84, 98, 140, 161, 266, 273] [140, 266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 9 11 17 11 17 9) (by decide +kernel)

private theorem sector0placement0aabab_excluded : Excluded (pack [98] [161, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 3 sector0placement0aababa_excluded sector0placement0aababb_excluded

private theorem sector0placement0aaba_excluded : Excluded (pack [98] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 1 0 sector0placement0aabaa_excluded sector0placement0aabab_excluded

private theorem sector0placement0aabbaaaaaaaaaa_excluded : Excluded (pack [266] [140] [140] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 0 (.split 5 0 (.split 4 5 (.split 4 7 (.split 5 4 (.split 5 8 (.split 4 1 (.split 5 1 (.double 5 8 15 13 16 9 13) (.double 5 8 12 13 16 9 16)) (.split 5 1 (.double 8 13 15 17 15 17 13) (.double 5 12 14 9 16 9 13))) (.double 5 13 16 17 16 17 13)) (.double 7 12 15 17 15 17 12)) (.double 7 10 15 17 15 17 10)) (.double 5 9 16 17 16 17 9)) (.double 6 11 14 17 14 17 11)) (.double 6 8 14 17 14 17 8)) (by decide +kernel)

private theorem sector0placement0aabbaaaaaaaaabaa_excluded : Excluded (pack [266] [140] [98, 266] [84] [98, 140, 161, 266] [84, 98, 266, 273]) :=
  verify_sound (cert := .split 2 3 (.split 4 2 (.split 4 6 (.split 5 2 (.split 5 3 (.split 4 0 (.split 5 0 (.double 5 8 14 13 15 9 13) (.double 5 8 12 13 15 9 15)) (.split 5 0 (.double 8 13 14 17 14 17 13) (.double 5 12 16 9 15 9 13))) (.double 7 12 14 17 14 17 12)) (.double 6 11 16 17 16 17 11)) (.double 7 10 14 17 14 17 10)) (.double 6 8 16 17 16 17 8)) (.split 4 0 (.split 4 8 (.split 5 0 (.split 5 5 (.split 4 1 (.split 5 1 (.double 5 12 14 9 15 9 13) (.double 8 13 16 17 16 17 13)) (.split 5 1 (.double 5 8 12 13 15 9 15) (.double 5 8 16 13 15 9 13))) (.double 7 12 16 17 16 17 12)) (.double 6 11 14 17 14 17 11)) (.double 7 10 16 17 16 17 10)) (.double 6 8 14 17 14 17 8))) (by decide +kernel)

private theorem sector0placement0aabbaaaaaaaaabab_excluded : Excluded (pack [266] [140] [98, 266] [84] [98, 140, 161, 266] [140, 161]) :=
  verify_sound (cert := .double 5 13 15 17 15 17 13) (by decide +kernel)

private theorem sector0placement0aabbaaaaaaaaaba_excluded : Excluded (pack [266] [140] [98, 266] [84] [98, 140, 161, 266] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 7 sector0placement0aabbaaaaaaaaabaa_excluded sector0placement0aabbaaaaaaaaabab_excluded

private theorem sector0placement0aabbaaaaaaaaabb_excluded : Excluded (pack [266] [140] [98, 266] [84] [84, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 9 15 17 15 17 9) (by decide +kernel)

private theorem sector0placement0aabbaaaaaaaaab_excluded : Excluded (pack [266] [140] [98, 266] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 4 sector0placement0aabbaaaaaaaaaba_excluded sector0placement0aabbaaaaaaaaabb_excluded

private theorem sector0placement0aabbaaaaaaaaa_excluded : Excluded (pack [266] [140] [98, 140, 266] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 1 sector0placement0aabbaaaaaaaaaa_excluded sector0placement0aabbaaaaaaaaab_excluded

private theorem sector0placement0aabbaaaaaaaab_excluded : Excluded (pack [266] [140] [84] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 1 (.split 5 1 (.split 4 5 (.split 4 6 (.split 5 3 (.split 5 8 (.split 4 0 (.split 5 0 (.double 5 8 14 13 16 9 13) (.double 5 8 12 13 16 9 16)) (.split 5 0 (.double 8 13 14 17 14 17 13) (.double 5 12 15 9 16 9 13))) (.double 5 13 16 17 16 17 13)) (.double 7 12 14 17 14 17 12)) (.double 7 10 14 17 14 17 10)) (.double 5 9 16 17 16 17 9)) (.double 6 11 15 17 15 17 11)) (.double 6 8 15 17 15 17 8)) (by decide +kernel)

private theorem sector0placement0aabbaaaaaaaa_excluded : Excluded (pack [266] [140] [84, 98, 140, 266] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 4 sector0placement0aabbaaaaaaaaa_excluded sector0placement0aabbaaaaaaaab_excluded

private theorem sector0placement0aabbaaaaaaabaa_excluded : Excluded (pack [266] [140] [161, 273] [84] [84, 98, 161, 273] [140, 161, 266, 273]) :=
  verify_sound (cert := .split 2 4 (.split 4 2 (.split 4 7 (.split 5 2 (.split 5 4 (.split 4 0 (.split 5 0 (.double 5 12 16 9 14 9 13) (.double 8 13 15 17 15 17 13)) (.split 5 0 (.double 5 8 12 13 14 9 14) (.double 5 8 15 13 14 9 13))) (.double 7 12 15 17 15 17 12)) (.double 6 11 16 17 16 17 11)) (.double 7 10 15 17 15 17 10)) (.double 6 8 16 17 16 17 8)) (.split 4 1 (.split 4 8 (.split 5 1 (.split 5 5 (.split 4 0 (.split 5 0 (.double 5 12 15 9 14 9 13) (.double 8 13 16 17 16 17 13)) (.split 5 0 (.double 5 8 12 13 14 9 14) (.double 5 8 16 13 14 9 13))) (.double 7 12 16 17 16 17 12)) (.double 6 11 15 17 15 17 11)) (.double 7 10 16 17 16 17 10)) (.double 6 8 15 17 15 17 8))) (by decide +kernel)

private theorem sector0placement0aabbaaaaaaabab_excluded : Excluded (pack [266] [140] [161, 273] [84] [84, 98, 161, 273] [84, 98]) :=
  verify_sound (cert := .double 5 13 14 17 14 17 13) (by decide +kernel)

private theorem sector0placement0aabbaaaaaaaba_excluded : Excluded (pack [266] [140] [161, 273] [84] [84, 98, 161, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 6 sector0placement0aabbaaaaaaabaa_excluded sector0placement0aabbaaaaaaabab_excluded

private theorem sector0placement0aabbaaaaaaabb_excluded : Excluded (pack [266] [140] [161, 273] [84] [140, 266] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 9 14 17 14 17 9) (by decide +kernel)

private theorem sector0placement0aabbaaaaaaab_excluded : Excluded (pack [266] [140] [161, 273] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 3 sector0placement0aabbaaaaaaaba_excluded sector0placement0aabbaaaaaaabb_excluded

private theorem sector0placement0aabbaaaaaaa_excluded : Excluded (pack [266] [140] [84, 98, 140, 161, 266, 273] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector0placement0aabbaaaaaaaa_excluded sector0placement0aabbaaaaaaab_excluded

private theorem sector0placement0aabbaaaaaabaaa_excluded : Excluded (pack [266] [140] [140] [266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 0 (.split 5 0 (.split 4 5 (.split 4 7 (.split 5 4 (.split 5 8 (.split 4 1 (.split 5 1 (.double 5 11 15 9 16 9 13) (.double 8 12 16 17 16 17 12)) (.split 5 1 (.double 5 10 11 13 16 9 16) (.double 5 10 14 13 16 9 13))) (.double 5 13 16 17 16 17 13)) (.double 7 12 15 17 15 17 12)) (.double 7 10 15 17 15 17 10)) (.double 5 9 16 17 16 17 9)) (.double 6 11 14 17 14 17 11)) (.double 6 8 14 17 14 17 8)) (by decide +kernel)

private theorem sector0placement0aabbaaaaaabaabaa_excluded : Excluded (pack [266] [140] [98, 266] [266] [98, 140, 161, 266] [84, 98, 266, 273]) :=
  verify_sound (cert := .split 2 3 (.split 4 2 (.split 4 6 (.split 5 2 (.split 5 3 (.split 4 0 (.split 5 0 (.double 5 11 14 9 15 9 13) (.double 8 12 15 17 15 17 12)) (.split 5 0 (.double 5 10 11 13 15 9 15) (.double 5 10 16 13 15 9 13))) (.double 7 12 14 17 14 17 12)) (.double 6 11 16 17 16 17 11)) (.double 7 10 14 17 14 17 10)) (.double 6 8 16 17 16 17 8)) (.split 4 0 (.split 4 8 (.split 5 0 (.split 5 5 (.split 4 1 (.split 5 1 (.double 5 10 14 13 15 9 13) (.double 5 10 11 13 15 9 15)) (.split 5 1 (.double 8 12 15 17 15 17 12) (.double 5 11 16 9 15 9 13))) (.double 7 12 16 17 16 17 12)) (.double 6 11 14 17 14 17 11)) (.double 7 10 16 17 16 17 10)) (.double 6 8 14 17 14 17 8))) (by decide +kernel)

private theorem sector0placement0aabbaaaaaabaabab_excluded : Excluded (pack [266] [140] [98, 266] [266] [98, 140, 161, 266] [140, 161]) :=
  verify_sound (cert := .double 5 13 15 17 15 17 13) (by decide +kernel)

private theorem sector0placement0aabbaaaaaabaaba_excluded : Excluded (pack [266] [140] [98, 266] [266] [98, 140, 161, 266] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 7 sector0placement0aabbaaaaaabaabaa_excluded sector0placement0aabbaaaaaabaabab_excluded

private theorem sector0placement0aabbaaaaaabaabb_excluded : Excluded (pack [266] [140] [98, 266] [266] [84, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 9 15 17 15 17 9) (by decide +kernel)

private theorem sector0placement0aabbaaaaaabaab_excluded : Excluded (pack [266] [140] [98, 266] [266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 4 sector0placement0aabbaaaaaabaaba_excluded sector0placement0aabbaaaaaabaabb_excluded

private theorem sector0placement0aabbaaaaaabaa_excluded : Excluded (pack [266] [140] [98, 140, 266] [266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 1 sector0placement0aabbaaaaaabaaa_excluded sector0placement0aabbaaaaaabaab_excluded

private theorem sector0placement0aabbaaaaaabab_excluded : Excluded (pack [266] [140] [84] [266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 1 (.split 5 1 (.split 4 5 (.split 4 6 (.split 5 3 (.split 5 8 (.split 4 0 (.split 5 0 (.double 5 11 14 9 16 9 13) (.double 8 12 16 17 16 17 12)) (.split 5 0 (.double 5 10 11 13 16 9 16) (.double 5 10 15 13 16 9 13))) (.double 5 13 16 17 16 17 13)) (.double 7 12 14 17 14 17 12)) (.double 7 10 14 17 14 17 10)) (.double 5 9 16 17 16 17 9)) (.double 6 11 15 17 15 17 11)) (.double 6 8 15 17 15 17 8)) (by decide +kernel)

private theorem sector0placement0aabbaaaaaaba_excluded : Excluded (pack [266] [140] [84, 98, 140, 266] [266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 4 sector0placement0aabbaaaaaabaa_excluded sector0placement0aabbaaaaaabab_excluded

private theorem sector0placement0aabbaaaaaabbaa_excluded : Excluded (pack [266] [140] [161, 273] [266] [84, 98, 161, 273] [140, 161, 266, 273]) :=
  verify_sound (cert := .split 2 4 (.split 4 2 (.split 4 7 (.split 5 2 (.split 5 4 (.split 4 0 (.split 5 0 (.double 5 10 16 13 14 9 13) (.double 5 10 11 13 14 9 14)) (.split 5 0 (.double 8 12 14 17 14 17 12) (.double 5 11 15 9 14 9 13))) (.double 7 12 15 17 15 17 12)) (.double 6 11 16 17 16 17 11)) (.double 7 10 15 17 15 17 10)) (.double 6 8 16 17 16 17 8)) (.split 4 1 (.split 4 8 (.split 5 1 (.split 5 5 (.split 4 0 (.split 5 0 (.double 5 10 15 13 14 9 13) (.double 5 10 11 13 14 9 14)) (.split 5 0 (.double 8 12 14 17 14 17 12) (.double 5 11 16 9 14 9 13))) (.double 7 12 16 17 16 17 12)) (.double 6 11 15 17 15 17 11)) (.double 7 10 16 17 16 17 10)) (.double 6 8 15 17 15 17 8))) (by decide +kernel)

private theorem sector0placement0aabbaaaaaabbab_excluded : Excluded (pack [266] [140] [161, 273] [266] [84, 98, 161, 273] [84, 98]) :=
  verify_sound (cert := .double 5 13 14 17 14 17 13) (by decide +kernel)

private theorem sector0placement0aabbaaaaaabba_excluded : Excluded (pack [266] [140] [161, 273] [266] [84, 98, 161, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 6 sector0placement0aabbaaaaaabbaa_excluded sector0placement0aabbaaaaaabbab_excluded

private theorem sector0placement0aabbaaaaaabbb_excluded : Excluded (pack [266] [140] [161, 273] [266] [140, 266] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 9 14 17 14 17 9) (by decide +kernel)

private theorem sector0placement0aabbaaaaaabb_excluded : Excluded (pack [266] [140] [161, 273] [266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 3 sector0placement0aabbaaaaaabba_excluded sector0placement0aabbaaaaaabbb_excluded

private theorem sector0placement0aabbaaaaaab_excluded : Excluded (pack [266] [140] [84, 98, 140, 161, 266, 273] [266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector0placement0aabbaaaaaaba_excluded sector0placement0aabbaaaaaabb_excluded

private theorem sector0placement0aabbaaaaaa_excluded : Excluded (pack [266] [140] [84, 98, 140, 161, 266, 273] [84, 266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 1 sector0placement0aabbaaaaaaa_excluded sector0placement0aabbaaaaaab_excluded

private theorem sector0placement0aabbaaaaab_excluded : Excluded (pack [266] [140] [84, 98, 140, 161, 266, 273] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 7 10 12 17 12 17 10) (by decide +kernel)

private theorem sector0placement0aabbaaaaa_excluded : Excluded (pack [266] [140] [84, 98, 140, 161, 266, 273] [84, 140, 266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 7 sector0placement0aabbaaaaaa_excluded sector0placement0aabbaaaaab_excluded

private theorem sector0placement0aabbaaaab_excluded : Excluded (pack [266] [140] [84, 98, 140, 161, 266, 273] [98] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 9 13 17 13 17 9) (by decide +kernel)

private theorem sector0placement0aabbaaaa_excluded : Excluded (pack [266] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 5 sector0placement0aabbaaaaa_excluded sector0placement0aabbaaaab_excluded

private theorem sector0placement0aabbaaab_excluded : Excluded (pack [266] [140] [84, 98, 140, 161, 266, 273] [161, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 6 8 11 17 11 17 8) (by decide +kernel)

private theorem sector0placement0aabbaaa_excluded : Excluded (pack [266] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 0 sector0placement0aabbaaaa_excluded sector0placement0aabbaaab_excluded

private theorem sector0placement0aabbaabaaaaaaaa_excluded : Excluded (pack [266] [98] [140] [266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 0 (.split 5 1 (.split 4 5 (.split 4 7 (.split 5 5 (.split 5 6 (.split 4 1 (.split 5 0 (.double 5 8 11 12 16 9 16) (.double 5 8 15 12 16 9 12)) (.split 5 0 (.double 5 11 14 9 16 9 12) (.double 8 12 15 17 15 17 12))) (.double 6 13 14 17 14 17 13)) (.double 5 12 16 17 16 17 12)) (.double 7 10 15 17 15 17 10)) (.double 5 9 16 17 16 17 9)) (.double 7 11 15 17 15 17 11)) (.double 6 8 14 17 14 17 8)) (by decide +kernel)

private theorem sector0placement0aabbaabaaaaaaabaa_excluded : Excluded (pack [266] [98] [98, 266] [266] [98, 140, 161, 266] [98, 140, 161, 266]) :=
  verify_sound (cert := .split 2 3 (.split 4 2 (.split 4 6 (.split 5 0 (.split 5 8 (.split 4 0 (.split 5 1 (.double 5 8 14 12 15 9 12) (.double 5 8 11 12 15 9 15)) (.split 5 1 (.double 8 12 14 17 14 17 12) (.double 5 11 16 9 15 9 12))) (.double 6 13 16 17 16 17 13)) (.double 7 11 14 17 14 17 11)) (.double 7 10 14 17 14 17 10)) (.double 6 8 16 17 16 17 8)) (.split 4 0 (.split 4 8 (.split 5 2 (.split 5 6 (.split 4 1 (.split 5 0 (.double 5 11 14 9 15 9 12) (.double 8 12 16 17 16 17 12)) (.split 5 0 (.double 5 8 11 12 15 9 15) (.double 5 8 16 12 15 9 12))) (.double 6 13 14 17 14 17 13)) (.double 7 11 16 17 16 17 11)) (.double 7 10 16 17 16 17 10)) (.double 6 8 14 17 14 17 8))) (by decide +kernel)

private theorem sector0placement0aabbaabaaaaaaabab_excluded : Excluded (pack [266] [98] [98, 266] [266] [98, 140, 161, 266] [84, 273]) :=
  verify_sound (cert := .double 5 12 15 17 15 17 12) (by decide +kernel)

private theorem sector0placement0aabbaabaaaaaaaba_excluded : Excluded (pack [266] [98] [98, 266] [266] [98, 140, 161, 266] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 4 sector0placement0aabbaabaaaaaaabaa_excluded sector0placement0aabbaabaaaaaaabab_excluded

private theorem sector0placement0aabbaabaaaaaaabb_excluded : Excluded (pack [266] [98] [98, 266] [266] [84, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 9 15 17 15 17 9) (by decide +kernel)

private theorem sector0placement0aabbaabaaaaaaab_excluded : Excluded (pack [266] [98] [98, 266] [266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 4 sector0placement0aabbaabaaaaaaaba_excluded sector0placement0aabbaabaaaaaaabb_excluded

private theorem sector0placement0aabbaabaaaaaaa_excluded : Excluded (pack [266] [98] [98, 140, 266] [266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 1 sector0placement0aabbaabaaaaaaaa_excluded sector0placement0aabbaabaaaaaaab_excluded

private theorem sector0placement0aabbaabaaaaaab_excluded : Excluded (pack [266] [98] [84] [266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 1 (.split 5 0 (.split 4 5 (.split 4 6 (.split 5 5 (.split 5 7 (.split 4 0 (.split 5 1 (.double 5 8 11 12 16 9 16) (.double 5 8 14 12 16 9 12)) (.split 5 1 (.double 5 11 15 9 16 9 12) (.double 8 12 14 17 14 17 12))) (.double 6 13 15 17 15 17 13)) (.double 5 12 16 17 16 17 12)) (.double 7 10 14 17 14 17 10)) (.double 5 9 16 17 16 17 9)) (.double 7 11 14 17 14 17 11)) (.double 6 8 15 17 15 17 8)) (by decide +kernel)

private theorem sector0placement0aabbaabaaaaaa_excluded : Excluded (pack [266] [98] [84, 98, 140, 266] [266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 4 sector0placement0aabbaabaaaaaaa_excluded sector0placement0aabbaabaaaaaab_excluded

private theorem sector0placement0aabbaabaaaaabaa_excluded : Excluded (pack [266] [98] [161, 273] [266] [84, 98, 161, 273] [84, 98, 161, 273]) :=
  verify_sound (cert := .split 2 4 (.split 4 2 (.split 4 7 (.split 5 1 (.split 5 8 (.split 4 0 (.split 5 0 (.double 8 12 15 17 15 17 12) (.double 5 11 16 9 14 9 12)) (.split 5 0 (.double 5 8 15 12 14 9 12) (.double 5 8 11 12 14 9 14))) (.double 6 13 16 17 16 17 13)) (.double 7 11 15 17 15 17 11)) (.double 7 10 15 17 15 17 10)) (.double 6 8 16 17 16 17 8)) (.split 4 1 (.split 4 8 (.split 5 2 (.split 5 7 (.split 4 0 (.split 5 0 (.double 8 12 16 17 16 17 12) (.double 5 11 15 9 14 9 12)) (.split 5 0 (.double 5 8 16 12 14 9 12) (.double 5 8 11 12 14 9 14))) (.double 6 13 15 17 15 17 13)) (.double 7 11 16 17 16 17 11)) (.double 7 10 16 17 16 17 10)) (.double 6 8 15 17 15 17 8))) (by decide +kernel)

private theorem sector0placement0aabbaabaaaaabab_excluded : Excluded (pack [266] [98] [161, 273] [266] [84, 98, 161, 273] [140, 266]) :=
  verify_sound (cert := .double 5 12 14 17 14 17 12) (by decide +kernel)

private theorem sector0placement0aabbaabaaaaaba_excluded : Excluded (pack [266] [98] [161, 273] [266] [84, 98, 161, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 3 sector0placement0aabbaabaaaaabaa_excluded sector0placement0aabbaabaaaaabab_excluded

private theorem sector0placement0aabbaabaaaaabb_excluded : Excluded (pack [266] [98] [161, 273] [266] [140, 266] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 9 14 17 14 17 9) (by decide +kernel)

private theorem sector0placement0aabbaabaaaaab_excluded : Excluded (pack [266] [98] [161, 273] [266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 3 sector0placement0aabbaabaaaaaba_excluded sector0placement0aabbaabaaaaabb_excluded

private theorem sector0placement0aabbaabaaaaa_excluded : Excluded (pack [266] [98] [84, 98, 140, 161, 266, 273] [266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector0placement0aabbaabaaaaaa_excluded sector0placement0aabbaabaaaaab_excluded

private theorem sector0placement0aabbaabaaaabaaa_excluded : Excluded (pack [266] [98] [140] [161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 0 (.split 5 1 (.split 4 5 (.split 4 7 (.split 5 5 (.split 5 6 (.split 4 1 (.split 5 0 (.double 8 11 16 17 16 17 11) (.double 5 13 15 9 16 9 12)) (.split 5 0 (.double 5 10 14 12 16 9 12) (.double 5 10 13 12 16 9 16))) (.double 6 13 14 17 14 17 13)) (.double 5 12 16 17 16 17 12)) (.double 7 10 15 17 15 17 10)) (.double 5 9 16 17 16 17 9)) (.double 7 11 15 17 15 17 11)) (.double 6 8 14 17 14 17 8)) (by decide +kernel)

private theorem sector0placement0aabbaabaaaabaabaa_excluded : Excluded (pack [266] [98] [98, 266] [161] [98, 140, 161, 266] [98, 140, 161, 266]) :=
  verify_sound (cert := .split 2 3 (.split 4 2 (.split 4 6 (.split 5 0 (.split 5 8 (.split 4 0 (.split 5 1 (.double 5 13 14 9 15 9 12) (.double 8 11 15 17 15 17 11)) (.split 5 1 (.double 5 10 13 12 15 9 15) (.double 5 10 16 12 15 9 12))) (.double 6 13 16 17 16 17 13)) (.double 7 11 14 17 14 17 11)) (.double 7 10 14 17 14 17 10)) (.double 6 8 16 17 16 17 8)) (.split 4 0 (.split 4 8 (.split 5 2 (.split 5 6 (.split 4 1 (.split 5 0 (.double 5 10 14 12 15 9 12) (.double 5 10 13 12 15 9 15)) (.split 5 0 (.double 8 11 15 17 15 17 11) (.double 5 13 16 9 15 9 12))) (.double 6 13 14 17 14 17 13)) (.double 7 11 16 17 16 17 11)) (.double 7 10 16 17 16 17 10)) (.double 6 8 14 17 14 17 8))) (by decide +kernel)

private theorem sector0placement0aabbaabaaaabaabab_excluded : Excluded (pack [266] [98] [98, 266] [161] [98, 140, 161, 266] [84, 273]) :=
  verify_sound (cert := .double 5 12 15 17 15 17 12) (by decide +kernel)

private theorem sector0placement0aabbaabaaaabaaba_excluded : Excluded (pack [266] [98] [98, 266] [161] [98, 140, 161, 266] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 4 sector0placement0aabbaabaaaabaabaa_excluded sector0placement0aabbaabaaaabaabab_excluded

private theorem sector0placement0aabbaabaaaabaabb_excluded : Excluded (pack [266] [98] [98, 266] [161] [84, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 9 15 17 15 17 9) (by decide +kernel)

private theorem sector0placement0aabbaabaaaabaab_excluded : Excluded (pack [266] [98] [98, 266] [161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 4 sector0placement0aabbaabaaaabaaba_excluded sector0placement0aabbaabaaaabaabb_excluded

private theorem sector0placement0aabbaabaaaabaa_excluded : Excluded (pack [266] [98] [98, 140, 266] [161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 1 sector0placement0aabbaabaaaabaaa_excluded sector0placement0aabbaabaaaabaab_excluded

private theorem sector0placement0aabbaabaaaabab_excluded : Excluded (pack [266] [98] [84] [161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 1 (.split 5 0 (.split 4 5 (.split 4 6 (.split 5 5 (.split 5 7 (.split 4 0 (.split 5 1 (.double 8 11 16 17 16 17 11) (.double 5 13 14 9 16 9 12)) (.split 5 1 (.double 5 10 15 12 16 9 12) (.double 5 10 13 12 16 9 16))) (.double 6 13 15 17 15 17 13)) (.double 5 12 16 17 16 17 12)) (.double 7 10 14 17 14 17 10)) (.double 5 9 16 17 16 17 9)) (.double 7 11 14 17 14 17 11)) (.double 6 8 15 17 15 17 8)) (by decide +kernel)

private theorem sector0placement0aabbaabaaaaba_excluded : Excluded (pack [266] [98] [84, 98, 140, 266] [161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 4 sector0placement0aabbaabaaaabaa_excluded sector0placement0aabbaabaaaabab_excluded

private theorem sector0placement0aabbaabaaaabbaa_excluded : Excluded (pack [266] [98] [161, 273] [161] [84, 98, 161, 273] [84, 98, 161, 273]) :=
  verify_sound (cert := .split 2 4 (.split 4 2 (.split 4 7 (.split 5 1 (.split 5 8 (.split 4 0 (.split 5 0 (.double 5 10 13 12 14 9 14) (.double 5 10 16 12 14 9 12)) (.split 5 0 (.double 5 13 15 9 14 9 12) (.double 8 11 14 17 14 17 11))) (.double 6 13 16 17 16 17 13)) (.double 7 11 15 17 15 17 11)) (.double 7 10 15 17 15 17 10)) (.double 6 8 16 17 16 17 8)) (.split 4 1 (.split 4 8 (.split 5 2 (.split 5 7 (.split 4 0 (.split 5 0 (.double 5 10 13 12 14 9 14) (.double 5 10 15 12 14 9 12)) (.split 5 0 (.double 5 13 16 9 14 9 12) (.double 8 11 14 17 14 17 11))) (.double 6 13 15 17 15 17 13)) (.double 7 11 16 17 16 17 11)) (.double 7 10 16 17 16 17 10)) (.double 6 8 15 17 15 17 8))) (by decide +kernel)

private theorem sector0placement0aabbaabaaaabbab_excluded : Excluded (pack [266] [98] [161, 273] [161] [84, 98, 161, 273] [140, 266]) :=
  verify_sound (cert := .double 5 12 14 17 14 17 12) (by decide +kernel)

private theorem sector0placement0aabbaabaaaabba_excluded : Excluded (pack [266] [98] [161, 273] [161] [84, 98, 161, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 3 sector0placement0aabbaabaaaabbaa_excluded sector0placement0aabbaabaaaabbab_excluded

private theorem sector0placement0aabbaabaaaabbb_excluded : Excluded (pack [266] [98] [161, 273] [161] [140, 266] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 9 14 17 14 17 9) (by decide +kernel)

private theorem sector0placement0aabbaabaaaabb_excluded : Excluded (pack [266] [98] [161, 273] [161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 3 sector0placement0aabbaabaaaabba_excluded sector0placement0aabbaabaaaabbb_excluded


end DegreeFour
