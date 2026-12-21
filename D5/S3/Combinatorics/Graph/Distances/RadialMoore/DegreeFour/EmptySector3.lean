/- GID: D5/S3/Combinatorics/Graph/Distances/RadialMoore/DegreeFour/EmptySector3
   generality: I
   mirror-B: none(waiver:covered-by-degree-four-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Distances/RadialMoore/DegreeFourRefutation.result; instance=D5/S3/Combinatorics/Graph/Distances/RadialMoore/DegreeFour/Boundary.every_sector_excluded
   digest: Check short-walk exclusion certificates for the listed block choices. -/

module

import all D5.S3.Combinatorics.Graph.Distances.RadialMoore.DegreeFour.EmptySector2

namespace DegreeFour
set_option maxHeartbeats 0
set_option maxRecDepth 10000

set_option cbv.maxSteps 400000
private theorem sector0placement0aabbaabaaaab_excluded : Excluded (pack [266] [98] [84, 98, 140, 161, 266, 273] [161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector0placement0aabbaabaaaaba_excluded sector0placement0aabbaabaaaabb_excluded

private theorem sector0placement0aabbaabaaaa_excluded : Excluded (pack [266] [98] [84, 98, 140, 161, 266, 273] [161, 266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 0 sector0placement0aabbaabaaaaa_excluded sector0placement0aabbaabaaaab_excluded

private theorem sector0placement0aabbaabaaab_excluded : Excluded (pack [266] [98] [84, 98, 140, 161, 266, 273] [98] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 7 10 11 17 11 17 10) (by decide +kernel)

private theorem sector0placement0aabbaabaaa_excluded : Excluded (pack [266] [98] [84, 98, 140, 161, 266, 273] [98, 161, 266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 6 sector0placement0aabbaabaaaa_excluded sector0placement0aabbaabaaab_excluded

private theorem sector0placement0aabbaabaab_excluded : Excluded (pack [266] [98] [84, 98, 140, 161, 266, 273] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 6 8 13 17 13 17 8) (by decide +kernel)

private theorem sector0placement0aabbaabaa_excluded : Excluded (pack [266] [98] [84, 98, 140, 161, 266, 273] [98, 140, 161, 266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 2 sector0placement0aabbaabaaa_excluded sector0placement0aabbaabaab_excluded

private theorem sector0placement0aabbaababaaaaaa_excluded : Excluded (pack [266] [266] [140] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 0 (.split 5 0 (.split 4 5 (.split 4 7 (.split 5 5 (.split 5 7 (.split 4 1 (.split 5 1 (.double 5 11 15 9 16 9 12) (.double 8 13 16 17 16 17 13)) (.split 5 1 (.double 5 10 11 12 16 9 16) (.double 5 10 14 12 16 9 12))) (.double 7 13 15 17 15 17 13)) (.double 5 12 16 17 16 17 12)) (.double 7 10 15 17 15 17 10)) (.double 5 9 16 17 16 17 9)) (.double 6 11 14 17 14 17 11)) (.double 6 8 14 17 14 17 8)) (by decide +kernel)

private theorem sector0placement0aabbaababaaaaabaa_excluded : Excluded (pack [266] [266] [98, 266] [140] [98, 140, 161, 266] [98, 140, 161, 266]) :=
  verify_sound (cert := .split 2 3 (.split 4 2 (.split 4 6 (.split 5 2 (.split 5 6 (.split 4 0 (.split 5 0 (.double 5 11 14 9 15 9 12) (.double 8 13 15 17 15 17 13)) (.split 5 0 (.double 5 10 11 12 15 9 15) (.double 5 10 16 12 15 9 12))) (.double 7 13 14 17 14 17 13)) (.double 6 11 16 17 16 17 11)) (.double 7 10 14 17 14 17 10)) (.double 6 8 16 17 16 17 8)) (.split 4 0 (.split 4 8 (.split 5 0 (.split 5 8 (.split 4 1 (.split 5 1 (.double 5 10 14 12 15 9 12) (.double 5 10 11 12 15 9 15)) (.split 5 1 (.double 8 13 15 17 15 17 13) (.double 5 11 16 9 15 9 12))) (.double 7 13 16 17 16 17 13)) (.double 6 11 14 17 14 17 11)) (.double 7 10 16 17 16 17 10)) (.double 6 8 14 17 14 17 8))) (by decide +kernel)

private theorem sector0placement0aabbaababaaaaabab_excluded : Excluded (pack [266] [266] [98, 266] [140] [98, 140, 161, 266] [84, 273]) :=
  verify_sound (cert := .double 5 12 15 17 15 17 12) (by decide +kernel)

private theorem sector0placement0aabbaababaaaaaba_excluded : Excluded (pack [266] [266] [98, 266] [140] [98, 140, 161, 266] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 4 sector0placement0aabbaababaaaaabaa_excluded sector0placement0aabbaababaaaaabab_excluded

private theorem sector0placement0aabbaababaaaaabb_excluded : Excluded (pack [266] [266] [98, 266] [140] [84, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 9 15 17 15 17 9) (by decide +kernel)

private theorem sector0placement0aabbaababaaaaab_excluded : Excluded (pack [266] [266] [98, 266] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 4 sector0placement0aabbaababaaaaaba_excluded sector0placement0aabbaababaaaaabb_excluded

private theorem sector0placement0aabbaababaaaaa_excluded : Excluded (pack [266] [266] [98, 140, 266] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 1 sector0placement0aabbaababaaaaaa_excluded sector0placement0aabbaababaaaaab_excluded

private theorem sector0placement0aabbaababaaaab_excluded : Excluded (pack [266] [266] [84] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 1 (.split 5 1 (.split 4 5 (.split 4 6 (.split 5 5 (.split 5 6 (.split 4 0 (.split 5 0 (.double 5 11 14 9 16 9 12) (.double 8 13 16 17 16 17 13)) (.split 5 0 (.double 5 10 11 12 16 9 16) (.double 5 10 15 12 16 9 12))) (.double 7 13 14 17 14 17 13)) (.double 5 12 16 17 16 17 12)) (.double 7 10 14 17 14 17 10)) (.double 5 9 16 17 16 17 9)) (.double 6 11 15 17 15 17 11)) (.double 6 8 15 17 15 17 8)) (by decide +kernel)

private theorem sector0placement0aabbaababaaaa_excluded : Excluded (pack [266] [266] [84, 98, 140, 266] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 4 sector0placement0aabbaababaaaaa_excluded sector0placement0aabbaababaaaab_excluded

private theorem sector0placement0aabbaababaaabaa_excluded : Excluded (pack [266] [266] [161, 273] [140] [84, 98, 161, 273] [84, 98, 161, 273]) :=
  verify_sound (cert := .split 2 4 (.split 4 2 (.split 4 7 (.split 5 2 (.split 5 7 (.split 4 0 (.split 5 0 (.double 5 10 16 12 14 9 12) (.double 5 10 11 12 14 9 14)) (.split 5 0 (.double 8 13 14 17 14 17 13) (.double 5 11 15 9 14 9 12))) (.double 7 13 15 17 15 17 13)) (.double 6 11 16 17 16 17 11)) (.double 7 10 15 17 15 17 10)) (.double 6 8 16 17 16 17 8)) (.split 4 1 (.split 4 8 (.split 5 1 (.split 5 8 (.split 4 0 (.split 5 0 (.double 5 10 15 12 14 9 12) (.double 5 10 11 12 14 9 14)) (.split 5 0 (.double 8 13 14 17 14 17 13) (.double 5 11 16 9 14 9 12))) (.double 7 13 16 17 16 17 13)) (.double 6 11 15 17 15 17 11)) (.double 7 10 16 17 16 17 10)) (.double 6 8 15 17 15 17 8))) (by decide +kernel)

private theorem sector0placement0aabbaababaaabab_excluded : Excluded (pack [266] [266] [161, 273] [140] [84, 98, 161, 273] [140, 266]) :=
  verify_sound (cert := .double 5 12 14 17 14 17 12) (by decide +kernel)

private theorem sector0placement0aabbaababaaaba_excluded : Excluded (pack [266] [266] [161, 273] [140] [84, 98, 161, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 3 sector0placement0aabbaababaaabaa_excluded sector0placement0aabbaababaaabab_excluded

private theorem sector0placement0aabbaababaaabb_excluded : Excluded (pack [266] [266] [161, 273] [140] [140, 266] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 9 14 17 14 17 9) (by decide +kernel)

private theorem sector0placement0aabbaababaaab_excluded : Excluded (pack [266] [266] [161, 273] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 3 sector0placement0aabbaababaaaba_excluded sector0placement0aabbaababaaabb_excluded

private theorem sector0placement0aabbaababaaa_excluded : Excluded (pack [266] [266] [84, 98, 140, 161, 266, 273] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector0placement0aabbaababaaaa_excluded sector0placement0aabbaababaaab_excluded

private theorem sector0placement0aabbaababaabaaa_excluded : Excluded (pack [266] [266] [140] [98] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 0 (.split 5 0 (.split 4 5 (.split 4 7 (.split 5 5 (.split 5 7 (.split 4 1 (.split 5 1 (.double 5 8 15 12 16 9 12) (.double 5 8 13 12 16 9 16)) (.split 5 1 (.double 8 12 15 17 15 17 12) (.double 5 13 14 9 16 9 12))) (.double 7 13 15 17 15 17 13)) (.double 5 12 16 17 16 17 12)) (.double 7 10 15 17 15 17 10)) (.double 5 9 16 17 16 17 9)) (.double 6 11 14 17 14 17 11)) (.double 6 8 14 17 14 17 8)) (by decide +kernel)

private theorem sector0placement0aabbaababaabaabaa_excluded : Excluded (pack [266] [266] [98, 266] [98] [98, 140, 161, 266] [98, 140, 161, 266]) :=
  verify_sound (cert := .split 2 3 (.split 4 2 (.split 4 6 (.split 5 2 (.split 5 6 (.split 4 0 (.split 5 0 (.double 5 8 14 12 15 9 12) (.double 5 8 13 12 15 9 15)) (.split 5 0 (.double 8 12 14 17 14 17 12) (.double 5 13 16 9 15 9 12))) (.double 7 13 14 17 14 17 13)) (.double 6 11 16 17 16 17 11)) (.double 7 10 14 17 14 17 10)) (.double 6 8 16 17 16 17 8)) (.split 4 0 (.split 4 8 (.split 5 0 (.split 5 8 (.split 4 1 (.split 5 1 (.double 5 13 14 9 15 9 12) (.double 8 12 16 17 16 17 12)) (.split 5 1 (.double 5 8 13 12 15 9 15) (.double 5 8 16 12 15 9 12))) (.double 7 13 16 17 16 17 13)) (.double 6 11 14 17 14 17 11)) (.double 7 10 16 17 16 17 10)) (.double 6 8 14 17 14 17 8))) (by decide +kernel)

private theorem sector0placement0aabbaababaabaabab_excluded : Excluded (pack [266] [266] [98, 266] [98] [98, 140, 161, 266] [84, 273]) :=
  verify_sound (cert := .double 5 12 15 17 15 17 12) (by decide +kernel)

private theorem sector0placement0aabbaababaabaaba_excluded : Excluded (pack [266] [266] [98, 266] [98] [98, 140, 161, 266] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 4 sector0placement0aabbaababaabaabaa_excluded sector0placement0aabbaababaabaabab_excluded

private theorem sector0placement0aabbaababaabaabb_excluded : Excluded (pack [266] [266] [98, 266] [98] [84, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 9 15 17 15 17 9) (by decide +kernel)

private theorem sector0placement0aabbaababaabaab_excluded : Excluded (pack [266] [266] [98, 266] [98] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 4 sector0placement0aabbaababaabaaba_excluded sector0placement0aabbaababaabaabb_excluded

private theorem sector0placement0aabbaababaabaa_excluded : Excluded (pack [266] [266] [98, 140, 266] [98] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 1 sector0placement0aabbaababaabaaa_excluded sector0placement0aabbaababaabaab_excluded

private theorem sector0placement0aabbaababaabab_excluded : Excluded (pack [266] [266] [84] [98] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 1 (.split 5 1 (.split 4 5 (.split 4 6 (.split 5 5 (.split 5 6 (.split 4 0 (.split 5 0 (.double 5 8 14 12 16 9 12) (.double 5 8 13 12 16 9 16)) (.split 5 0 (.double 8 12 14 17 14 17 12) (.double 5 13 15 9 16 9 12))) (.double 7 13 14 17 14 17 13)) (.double 5 12 16 17 16 17 12)) (.double 7 10 14 17 14 17 10)) (.double 5 9 16 17 16 17 9)) (.double 6 11 15 17 15 17 11)) (.double 6 8 15 17 15 17 8)) (by decide +kernel)

private theorem sector0placement0aabbaababaaba_excluded : Excluded (pack [266] [266] [84, 98, 140, 266] [98] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 4 sector0placement0aabbaababaabaa_excluded sector0placement0aabbaababaabab_excluded

private theorem sector0placement0aabbaababaabbaa_excluded : Excluded (pack [266] [266] [161, 273] [98] [84, 98, 161, 273] [84, 98, 161, 273]) :=
  verify_sound (cert := .split 2 4 (.split 4 2 (.split 4 7 (.split 5 2 (.split 5 7 (.split 4 0 (.split 5 0 (.double 5 13 16 9 14 9 12) (.double 8 12 15 17 15 17 12)) (.split 5 0 (.double 5 8 13 12 14 9 14) (.double 5 8 15 12 14 9 12))) (.double 7 13 15 17 15 17 13)) (.double 6 11 16 17 16 17 11)) (.double 7 10 15 17 15 17 10)) (.double 6 8 16 17 16 17 8)) (.split 4 1 (.split 4 8 (.split 5 1 (.split 5 8 (.split 4 0 (.split 5 0 (.double 5 13 15 9 14 9 12) (.double 8 12 16 17 16 17 12)) (.split 5 0 (.double 5 8 13 12 14 9 14) (.double 5 8 16 12 14 9 12))) (.double 7 13 16 17 16 17 13)) (.double 6 11 15 17 15 17 11)) (.double 7 10 16 17 16 17 10)) (.double 6 8 15 17 15 17 8))) (by decide +kernel)

private theorem sector0placement0aabbaababaabbab_excluded : Excluded (pack [266] [266] [161, 273] [98] [84, 98, 161, 273] [140, 266]) :=
  verify_sound (cert := .double 5 12 14 17 14 17 12) (by decide +kernel)

private theorem sector0placement0aabbaababaabba_excluded : Excluded (pack [266] [266] [161, 273] [98] [84, 98, 161, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 3 sector0placement0aabbaababaabbaa_excluded sector0placement0aabbaababaabbab_excluded

private theorem sector0placement0aabbaababaabbb_excluded : Excluded (pack [266] [266] [161, 273] [98] [140, 266] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 9 14 17 14 17 9) (by decide +kernel)

private theorem sector0placement0aabbaababaabb_excluded : Excluded (pack [266] [266] [161, 273] [98] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 3 sector0placement0aabbaababaabba_excluded sector0placement0aabbaababaabbb_excluded

private theorem sector0placement0aabbaababaab_excluded : Excluded (pack [266] [266] [84, 98, 140, 161, 266, 273] [98] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector0placement0aabbaababaaba_excluded sector0placement0aabbaababaabb_excluded

private theorem sector0placement0aabbaababaa_excluded : Excluded (pack [266] [266] [84, 98, 140, 161, 266, 273] [98, 140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 1 sector0placement0aabbaababaaa_excluded sector0placement0aabbaababaab_excluded

private theorem sector0placement0aabbaababab_excluded : Excluded (pack [266] [266] [84, 98, 140, 161, 266, 273] [266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 7 10 13 17 13 17 10) (by decide +kernel)

private theorem sector0placement0aabbaababa_excluded : Excluded (pack [266] [266] [84, 98, 140, 161, 266, 273] [98, 140, 266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 8 sector0placement0aabbaababaa_excluded sector0placement0aabbaababab_excluded

private theorem sector0placement0aabbaababb_excluded : Excluded (pack [266] [266] [84, 98, 140, 161, 266, 273] [161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 6 8 11 17 11 17 8) (by decide +kernel)

private theorem sector0placement0aabbaabab_excluded : Excluded (pack [266] [266] [84, 98, 140, 161, 266, 273] [98, 140, 161, 266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 0 sector0placement0aabbaababa_excluded sector0placement0aabbaababb_excluded

private theorem sector0placement0aabbaaba_excluded : Excluded (pack [266] [98, 266] [84, 98, 140, 161, 266, 273] [98, 140, 161, 266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 1 3 sector0placement0aabbaabaa_excluded sector0placement0aabbaabab_excluded

private theorem sector0placement0aabbaabb_excluded : Excluded (pack [266] [98, 266] [84, 98, 140, 161, 266, 273] [84, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 9 12 17 12 17 9) (by decide +kernel)

private theorem sector0placement0aabbaab_excluded : Excluded (pack [266] [98, 266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 4 sector0placement0aabbaaba_excluded sector0placement0aabbaabb_excluded

private theorem sector0placement0aabbaa_excluded : Excluded (pack [266] [98, 140, 266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 1 1 sector0placement0aabbaaa_excluded sector0placement0aabbaab_excluded

private theorem sector0placement0aabbabaaaaaaa_excluded : Excluded (pack [266] [84] [140] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 0 (.split 5 1 (.split 4 5 (.split 4 7 (.split 5 3 (.split 5 8 (.split 4 1 (.split 5 0 (.double 5 8 11 13 16 9 16) (.double 5 8 15 13 16 9 13)) (.split 5 0 (.double 5 11 14 9 16 9 13) (.double 8 13 15 17 15 17 13))) (.double 5 13 16 17 16 17 13)) (.double 6 12 14 17 14 17 12)) (.double 7 10 15 17 15 17 10)) (.double 5 9 16 17 16 17 9)) (.double 7 11 15 17 15 17 11)) (.double 6 8 14 17 14 17 8)) (by decide +kernel)

private theorem sector0placement0aabbabaaaaaabaa_excluded : Excluded (pack [266] [84] [98, 266] [140] [98, 140, 161, 266] [84, 98, 266, 273]) :=
  verify_sound (cert := .split 2 3 (.split 4 2 (.split 4 6 (.split 5 0 (.split 5 5 (.split 4 0 (.split 5 1 (.double 5 8 14 13 15 9 13) (.double 5 8 11 13 15 9 15)) (.split 5 1 (.double 8 13 14 17 14 17 13) (.double 5 11 16 9 15 9 13))) (.double 6 12 16 17 16 17 12)) (.double 7 11 14 17 14 17 11)) (.double 7 10 14 17 14 17 10)) (.double 6 8 16 17 16 17 8)) (.split 4 0 (.split 4 8 (.split 5 2 (.split 5 3 (.split 4 1 (.split 5 0 (.double 5 11 14 9 15 9 13) (.double 8 13 16 17 16 17 13)) (.split 5 0 (.double 5 8 11 13 15 9 15) (.double 5 8 16 13 15 9 13))) (.double 6 12 14 17 14 17 12)) (.double 7 11 16 17 16 17 11)) (.double 7 10 16 17 16 17 10)) (.double 6 8 14 17 14 17 8))) (by decide +kernel)

private theorem sector0placement0aabbabaaaaaabab_excluded : Excluded (pack [266] [84] [98, 266] [140] [98, 140, 161, 266] [140, 161]) :=
  verify_sound (cert := .double 5 13 15 17 15 17 13) (by decide +kernel)

private theorem sector0placement0aabbabaaaaaaba_excluded : Excluded (pack [266] [84] [98, 266] [140] [98, 140, 161, 266] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 7 sector0placement0aabbabaaaaaabaa_excluded sector0placement0aabbabaaaaaabab_excluded

private theorem sector0placement0aabbabaaaaaabb_excluded : Excluded (pack [266] [84] [98, 266] [140] [84, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 9 15 17 15 17 9) (by decide +kernel)

private theorem sector0placement0aabbabaaaaaab_excluded : Excluded (pack [266] [84] [98, 266] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 4 sector0placement0aabbabaaaaaaba_excluded sector0placement0aabbabaaaaaabb_excluded

private theorem sector0placement0aabbabaaaaaa_excluded : Excluded (pack [266] [84] [98, 140, 266] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 1 sector0placement0aabbabaaaaaaa_excluded sector0placement0aabbabaaaaaab_excluded

private theorem sector0placement0aabbabaaaaab_excluded : Excluded (pack [266] [84] [84] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 1 (.split 5 0 (.split 4 5 (.split 4 6 (.split 5 4 (.split 5 8 (.split 4 0 (.split 5 1 (.double 5 8 11 13 16 9 16) (.double 5 8 14 13 16 9 13)) (.split 5 1 (.double 5 11 15 9 16 9 13) (.double 8 13 14 17 14 17 13))) (.double 5 13 16 17 16 17 13)) (.double 6 12 15 17 15 17 12)) (.double 7 10 14 17 14 17 10)) (.double 5 9 16 17 16 17 9)) (.double 7 11 14 17 14 17 11)) (.double 6 8 15 17 15 17 8)) (by decide +kernel)

private theorem sector0placement0aabbabaaaaa_excluded : Excluded (pack [266] [84] [84, 98, 140, 266] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 4 sector0placement0aabbabaaaaaa_excluded sector0placement0aabbabaaaaab_excluded

private theorem sector0placement0aabbabaaaabaa_excluded : Excluded (pack [266] [84] [161, 273] [140] [84, 98, 161, 273] [140, 161, 266, 273]) :=
  verify_sound (cert := .split 2 4 (.split 4 2 (.split 4 7 (.split 5 1 (.split 5 5 (.split 4 0 (.split 5 0 (.double 8 13 15 17 15 17 13) (.double 5 11 16 9 14 9 13)) (.split 5 0 (.double 5 8 15 13 14 9 13) (.double 5 8 11 13 14 9 14))) (.double 6 12 16 17 16 17 12)) (.double 7 11 15 17 15 17 11)) (.double 7 10 15 17 15 17 10)) (.double 6 8 16 17 16 17 8)) (.split 4 1 (.split 4 8 (.split 5 2 (.split 5 4 (.split 4 0 (.split 5 0 (.double 8 13 16 17 16 17 13) (.double 5 11 15 9 14 9 13)) (.split 5 0 (.double 5 8 16 13 14 9 13) (.double 5 8 11 13 14 9 14))) (.double 6 12 15 17 15 17 12)) (.double 7 11 16 17 16 17 11)) (.double 7 10 16 17 16 17 10)) (.double 6 8 15 17 15 17 8))) (by decide +kernel)

private theorem sector0placement0aabbabaaaabab_excluded : Excluded (pack [266] [84] [161, 273] [140] [84, 98, 161, 273] [84, 98]) :=
  verify_sound (cert := .double 5 13 14 17 14 17 13) (by decide +kernel)

private theorem sector0placement0aabbabaaaaba_excluded : Excluded (pack [266] [84] [161, 273] [140] [84, 98, 161, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 6 sector0placement0aabbabaaaabaa_excluded sector0placement0aabbabaaaabab_excluded

private theorem sector0placement0aabbabaaaabb_excluded : Excluded (pack [266] [84] [161, 273] [140] [140, 266] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 9 14 17 14 17 9) (by decide +kernel)

private theorem sector0placement0aabbabaaaab_excluded : Excluded (pack [266] [84] [161, 273] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 3 sector0placement0aabbabaaaaba_excluded sector0placement0aabbabaaaabb_excluded

private theorem sector0placement0aabbabaaaa_excluded : Excluded (pack [266] [84] [84, 98, 140, 161, 266, 273] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector0placement0aabbabaaaaa_excluded sector0placement0aabbabaaaab_excluded

private theorem sector0placement0aabbabaaabaaa_excluded : Excluded (pack [266] [84] [140] [273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 0 (.split 5 1 (.split 4 5 (.split 4 7 (.split 5 3 (.split 5 8 (.split 4 1 (.split 5 0 (.double 8 11 16 17 16 17 11) (.double 5 12 15 9 16 9 13)) (.split 5 0 (.double 5 10 14 13 16 9 13) (.double 5 10 12 13 16 9 16))) (.double 5 13 16 17 16 17 13)) (.double 6 12 14 17 14 17 12)) (.double 7 10 15 17 15 17 10)) (.double 5 9 16 17 16 17 9)) (.double 7 11 15 17 15 17 11)) (.double 6 8 14 17 14 17 8)) (by decide +kernel)

private theorem sector0placement0aabbabaaabaabaa_excluded : Excluded (pack [266] [84] [98, 266] [273] [98, 140, 161, 266] [84, 98, 266, 273]) :=
  verify_sound (cert := .split 2 3 (.split 4 2 (.split 4 6 (.split 5 0 (.split 5 5 (.split 4 0 (.split 5 1 (.double 5 12 14 9 15 9 13) (.double 8 11 15 17 15 17 11)) (.split 5 1 (.double 5 10 12 13 15 9 15) (.double 5 10 16 13 15 9 13))) (.double 6 12 16 17 16 17 12)) (.double 7 11 14 17 14 17 11)) (.double 7 10 14 17 14 17 10)) (.double 6 8 16 17 16 17 8)) (.split 4 0 (.split 4 8 (.split 5 2 (.split 5 3 (.split 4 1 (.split 5 0 (.double 5 10 14 13 15 9 13) (.double 5 10 12 13 15 9 15)) (.split 5 0 (.double 8 11 15 17 15 17 11) (.double 5 12 16 9 15 9 13))) (.double 6 12 14 17 14 17 12)) (.double 7 11 16 17 16 17 11)) (.double 7 10 16 17 16 17 10)) (.double 6 8 14 17 14 17 8))) (by decide +kernel)

private theorem sector0placement0aabbabaaabaabab_excluded : Excluded (pack [266] [84] [98, 266] [273] [98, 140, 161, 266] [140, 161]) :=
  verify_sound (cert := .double 5 13 15 17 15 17 13) (by decide +kernel)

private theorem sector0placement0aabbabaaabaaba_excluded : Excluded (pack [266] [84] [98, 266] [273] [98, 140, 161, 266] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 7 sector0placement0aabbabaaabaabaa_excluded sector0placement0aabbabaaabaabab_excluded

private theorem sector0placement0aabbabaaabaabb_excluded : Excluded (pack [266] [84] [98, 266] [273] [84, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 9 15 17 15 17 9) (by decide +kernel)

private theorem sector0placement0aabbabaaabaab_excluded : Excluded (pack [266] [84] [98, 266] [273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 4 sector0placement0aabbabaaabaaba_excluded sector0placement0aabbabaaabaabb_excluded

private theorem sector0placement0aabbabaaabaa_excluded : Excluded (pack [266] [84] [98, 140, 266] [273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 1 sector0placement0aabbabaaabaaa_excluded sector0placement0aabbabaaabaab_excluded

private theorem sector0placement0aabbabaaabab_excluded : Excluded (pack [266] [84] [84] [273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 1 (.split 5 0 (.split 4 5 (.split 4 6 (.split 5 4 (.split 5 8 (.split 4 0 (.split 5 1 (.double 8 11 16 17 16 17 11) (.double 5 12 14 9 16 9 13)) (.split 5 1 (.double 5 10 15 13 16 9 13) (.double 5 10 12 13 16 9 16))) (.double 5 13 16 17 16 17 13)) (.double 6 12 15 17 15 17 12)) (.double 7 10 14 17 14 17 10)) (.double 5 9 16 17 16 17 9)) (.double 7 11 14 17 14 17 11)) (.double 6 8 15 17 15 17 8)) (by decide +kernel)

private theorem sector0placement0aabbabaaaba_excluded : Excluded (pack [266] [84] [84, 98, 140, 266] [273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 4 sector0placement0aabbabaaabaa_excluded sector0placement0aabbabaaabab_excluded

private theorem sector0placement0aabbabaaabbaa_excluded : Excluded (pack [266] [84] [161, 273] [273] [84, 98, 161, 273] [140, 161, 266, 273]) :=
  verify_sound (cert := .split 2 4 (.split 4 2 (.split 4 7 (.split 5 1 (.split 5 5 (.split 4 0 (.split 5 0 (.double 5 10 12 13 14 9 14) (.double 5 10 16 13 14 9 13)) (.split 5 0 (.double 5 12 15 9 14 9 13) (.double 8 11 14 17 14 17 11))) (.double 6 12 16 17 16 17 12)) (.double 7 11 15 17 15 17 11)) (.double 7 10 15 17 15 17 10)) (.double 6 8 16 17 16 17 8)) (.split 4 1 (.split 4 8 (.split 5 2 (.split 5 4 (.split 4 0 (.split 5 0 (.double 5 10 12 13 14 9 14) (.double 5 10 15 13 14 9 13)) (.split 5 0 (.double 5 12 16 9 14 9 13) (.double 8 11 14 17 14 17 11))) (.double 6 12 15 17 15 17 12)) (.double 7 11 16 17 16 17 11)) (.double 7 10 16 17 16 17 10)) (.double 6 8 15 17 15 17 8))) (by decide +kernel)

private theorem sector0placement0aabbabaaabbab_excluded : Excluded (pack [266] [84] [161, 273] [273] [84, 98, 161, 273] [84, 98]) :=
  verify_sound (cert := .double 5 13 14 17 14 17 13) (by decide +kernel)

private theorem sector0placement0aabbabaaabba_excluded : Excluded (pack [266] [84] [161, 273] [273] [84, 98, 161, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 6 sector0placement0aabbabaaabbaa_excluded sector0placement0aabbabaaabbab_excluded

private theorem sector0placement0aabbabaaabbb_excluded : Excluded (pack [266] [84] [161, 273] [273] [140, 266] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 9 14 17 14 17 9) (by decide +kernel)

private theorem sector0placement0aabbabaaabb_excluded : Excluded (pack [266] [84] [161, 273] [273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 3 sector0placement0aabbabaaabba_excluded sector0placement0aabbabaaabbb_excluded

private theorem sector0placement0aabbabaaab_excluded : Excluded (pack [266] [84] [84, 98, 140, 161, 266, 273] [273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector0placement0aabbabaaaba_excluded sector0placement0aabbabaaabb_excluded

private theorem sector0placement0aabbabaaa_excluded : Excluded (pack [266] [84] [84, 98, 140, 161, 266, 273] [140, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 0 sector0placement0aabbabaaaa_excluded sector0placement0aabbabaaab_excluded

private theorem sector0placement0aabbabaab_excluded : Excluded (pack [266] [84] [84, 98, 140, 161, 266, 273] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 7 10 11 17 11 17 10) (by decide +kernel)

private theorem sector0placement0aabbabaa_excluded : Excluded (pack [266] [84] [84, 98, 140, 161, 266, 273] [84, 140, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 6 sector0placement0aabbabaaa_excluded sector0placement0aabbabaab_excluded

private theorem sector0placement0aabbabab_excluded : Excluded (pack [266] [84] [84, 98, 140, 161, 266, 273] [161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 9 13 17 13 17 9) (by decide +kernel)

private theorem sector0placement0aabbaba_excluded : Excluded (pack [266] [84] [84, 98, 140, 161, 266, 273] [84, 140, 161, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 5 sector0placement0aabbabaa_excluded sector0placement0aabbabab_excluded

private theorem sector0placement0aabbabb_excluded : Excluded (pack [266] [84] [84, 98, 140, 161, 266, 273] [98, 266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 6 8 12 17 12 17 8) (by decide +kernel)

private theorem sector0placement0aabbab_excluded : Excluded (pack [266] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 1 sector0placement0aabbaba_excluded sector0placement0aabbabb_excluded

private theorem sector0placement0aabba_excluded : Excluded (pack [266] [84, 98, 140, 266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 1 4 sector0placement0aabbaa_excluded sector0placement0aabbab_excluded

private theorem sector0placement0aabbbaaaaaaaa_excluded : Excluded (pack [266] [161] [140] [98] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 0 (.split 5 2 (.split 4 5 (.split 4 7 (.split 5 4 (.split 5 6 (.split 4 1 (.split 5 0 (.double 5 13 15 9 16 9 11) (.double 8 12 16 17 16 17 12)) (.split 5 0 (.double 5 10 13 11 16 9 16) (.double 5 10 14 11 16 9 11))) (.double 6 13 14 17 14 17 13)) (.double 7 12 15 17 15 17 12)) (.double 7 10 15 17 15 17 10)) (.double 5 9 16 17 16 17 9)) (.double 5 11 16 17 16 17 11)) (.double 6 8 14 17 14 17 8)) (by decide +kernel)

private theorem sector0placement0aabbbaaaaaaabaa_excluded : Excluded (pack [266] [161] [98, 266] [98] [98, 140, 161, 266] [84, 140, 161, 273]) :=
  verify_sound (cert := .split 2 3 (.split 4 2 (.split 4 6 (.split 5 3 (.split 5 8 (.split 4 0 (.split 5 0 (.double 8 12 15 17 15 17 12) (.double 5 13 14 9 15 9 11)) (.split 5 0 (.double 5 10 16 11 15 9 11) (.double 5 10 13 11 15 9 15))) (.double 6 13 16 17 16 17 13)) (.double 7 12 14 17 14 17 12)) (.double 7 10 14 17 14 17 10)) (.double 6 8 16 17 16 17 8)) (.split 4 0 (.split 4 8 (.split 5 5 (.split 5 6 (.split 4 1 (.split 5 0 (.double 5 10 13 11 15 9 15) (.double 5 10 14 11 15 9 11)) (.split 5 0 (.double 5 13 16 9 15 9 11) (.double 8 12 15 17 15 17 12))) (.double 6 13 14 17 14 17 13)) (.double 7 12 16 17 16 17 12)) (.double 7 10 16 17 16 17 10)) (.double 6 8 14 17 14 17 8))) (by decide +kernel)

private theorem sector0placement0aabbbaaaaaaabab_excluded : Excluded (pack [266] [161] [98, 266] [98] [98, 140, 161, 266] [98, 266]) :=
  verify_sound (cert := .double 5 11 15 17 15 17 11) (by decide +kernel)

private theorem sector0placement0aabbbaaaaaaaba_excluded : Excluded (pack [266] [161] [98, 266] [98] [98, 140, 161, 266] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 1 sector0placement0aabbbaaaaaaabaa_excluded sector0placement0aabbbaaaaaaabab_excluded

private theorem sector0placement0aabbbaaaaaaabb_excluded : Excluded (pack [266] [161] [98, 266] [98] [84, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 9 15 17 15 17 9) (by decide +kernel)

private theorem sector0placement0aabbbaaaaaaab_excluded : Excluded (pack [266] [161] [98, 266] [98] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 4 sector0placement0aabbbaaaaaaaba_excluded sector0placement0aabbbaaaaaaabb_excluded

private theorem sector0placement0aabbbaaaaaaa_excluded : Excluded (pack [266] [161] [98, 140, 266] [98] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 1 sector0placement0aabbbaaaaaaaa_excluded sector0placement0aabbbaaaaaaab_excluded

private theorem sector0placement0aabbbaaaaaab_excluded : Excluded (pack [266] [161] [84] [98] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 1 (.split 5 2 (.split 4 5 (.split 4 6 (.split 5 3 (.split 5 7 (.split 4 0 (.split 5 0 (.double 8 12 16 17 16 17 12) (.double 5 13 14 9 16 9 11)) (.split 5 0 (.double 5 10 15 11 16 9 11) (.double 5 10 13 11 16 9 16))) (.double 6 13 15 17 15 17 13)) (.double 7 12 14 17 14 17 12)) (.double 7 10 14 17 14 17 10)) (.double 5 9 16 17 16 17 9)) (.double 5 11 16 17 16 17 11)) (.double 6 8 15 17 15 17 8)) (by decide +kernel)

private theorem sector0placement0aabbbaaaaaa_excluded : Excluded (pack [266] [161] [84, 98, 140, 266] [98] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 4 sector0placement0aabbbaaaaaaa_excluded sector0placement0aabbbaaaaaab_excluded

private theorem sector0placement0aabbbaaaaabaa_excluded : Excluded (pack [266] [161] [161, 273] [98] [84, 98, 161, 273] [84, 98, 140, 266]) :=
  verify_sound (cert := .split 2 4 (.split 4 2 (.split 4 7 (.split 5 4 (.split 5 8 (.split 4 0 (.split 5 1 (.double 5 10 16 11 14 9 11) (.double 5 10 13 11 14 9 14)) (.split 5 1 (.double 8 12 14 17 14 17 12) (.double 5 13 15 9 14 9 11))) (.double 6 13 16 17 16 17 13)) (.double 7 12 15 17 15 17 12)) (.double 7 10 15 17 15 17 10)) (.double 6 8 16 17 16 17 8)) (.split 4 1 (.split 4 8 (.split 5 5 (.split 5 7 (.split 4 0 (.split 5 1 (.double 5 10 13 11 14 9 14) (.double 5 10 15 11 14 9 11)) (.split 5 1 (.double 5 13 16 9 14 9 11) (.double 8 12 14 17 14 17 12))) (.double 6 13 15 17 15 17 13)) (.double 7 12 16 17 16 17 12)) (.double 7 10 16 17 16 17 10)) (.double 6 8 15 17 15 17 8))) (by decide +kernel)

private theorem sector0placement0aabbbaaaaabab_excluded : Excluded (pack [266] [161] [161, 273] [98] [84, 98, 161, 273] [161, 273]) :=
  verify_sound (cert := .double 5 11 14 17 14 17 11) (by decide +kernel)

private theorem sector0placement0aabbbaaaaaba_excluded : Excluded (pack [266] [161] [161, 273] [98] [84, 98, 161, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 0 sector0placement0aabbbaaaaabaa_excluded sector0placement0aabbbaaaaabab_excluded

private theorem sector0placement0aabbbaaaaabb_excluded : Excluded (pack [266] [161] [161, 273] [98] [140, 266] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 9 14 17 14 17 9) (by decide +kernel)

private theorem sector0placement0aabbbaaaaab_excluded : Excluded (pack [266] [161] [161, 273] [98] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 3 sector0placement0aabbbaaaaaba_excluded sector0placement0aabbbaaaaabb_excluded

private theorem sector0placement0aabbbaaaaa_excluded : Excluded (pack [266] [161] [84, 98, 140, 161, 266, 273] [98] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector0placement0aabbbaaaaaa_excluded sector0placement0aabbbaaaaab_excluded

private theorem sector0placement0aabbbaaaabaaa_excluded : Excluded (pack [266] [161] [140] [273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 0 (.split 5 2 (.split 4 5 (.split 4 7 (.split 5 4 (.split 5 6 (.split 4 1 (.split 5 0 (.double 5 8 15 11 16 9 11) (.double 5 8 12 11 16 9 16)) (.split 5 0 (.double 8 11 15 17 15 17 11) (.double 5 12 14 9 16 9 11))) (.double 6 13 14 17 14 17 13)) (.double 7 12 15 17 15 17 12)) (.double 7 10 15 17 15 17 10)) (.double 5 9 16 17 16 17 9)) (.double 5 11 16 17 16 17 11)) (.double 6 8 14 17 14 17 8)) (by decide +kernel)

private theorem sector0placement0aabbbaaaabaabaa_excluded : Excluded (pack [266] [161] [98, 266] [273] [98, 140, 161, 266] [84, 140, 161, 273]) :=
  verify_sound (cert := .split 2 3 (.split 4 2 (.split 4 6 (.split 5 3 (.split 5 8 (.split 4 0 (.split 5 0 (.double 5 8 12 11 15 9 15) (.double 5 8 14 11 15 9 11)) (.split 5 0 (.double 5 12 16 9 15 9 11) (.double 8 11 14 17 14 17 11))) (.double 6 13 16 17 16 17 13)) (.double 7 12 14 17 14 17 12)) (.double 7 10 14 17 14 17 10)) (.double 6 8 16 17 16 17 8)) (.split 4 0 (.split 4 8 (.split 5 5 (.split 5 6 (.split 4 1 (.split 5 0 (.double 8 11 16 17 16 17 11) (.double 5 12 14 9 15 9 11)) (.split 5 0 (.double 5 8 16 11 15 9 11) (.double 5 8 12 11 15 9 15))) (.double 6 13 14 17 14 17 13)) (.double 7 12 16 17 16 17 12)) (.double 7 10 16 17 16 17 10)) (.double 6 8 14 17 14 17 8))) (by decide +kernel)

private theorem sector0placement0aabbbaaaabaabab_excluded : Excluded (pack [266] [161] [98, 266] [273] [98, 140, 161, 266] [98, 266]) :=
  verify_sound (cert := .double 5 11 15 17 15 17 11) (by decide +kernel)

private theorem sector0placement0aabbbaaaabaaba_excluded : Excluded (pack [266] [161] [98, 266] [273] [98, 140, 161, 266] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 1 sector0placement0aabbbaaaabaabaa_excluded sector0placement0aabbbaaaabaabab_excluded

private theorem sector0placement0aabbbaaaabaabb_excluded : Excluded (pack [266] [161] [98, 266] [273] [84, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 9 15 17 15 17 9) (by decide +kernel)

private theorem sector0placement0aabbbaaaabaab_excluded : Excluded (pack [266] [161] [98, 266] [273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 4 sector0placement0aabbbaaaabaaba_excluded sector0placement0aabbbaaaabaabb_excluded

private theorem sector0placement0aabbbaaaabaa_excluded : Excluded (pack [266] [161] [98, 140, 266] [273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 1 sector0placement0aabbbaaaabaaa_excluded sector0placement0aabbbaaaabaab_excluded

private theorem sector0placement0aabbbaaaabab_excluded : Excluded (pack [266] [161] [84] [273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 1 (.split 5 2 (.split 4 5 (.split 4 6 (.split 5 3 (.split 5 7 (.split 4 0 (.split 5 0 (.double 5 8 12 11 16 9 16) (.double 5 8 14 11 16 9 11)) (.split 5 0 (.double 5 12 15 9 16 9 11) (.double 8 11 14 17 14 17 11))) (.double 6 13 15 17 15 17 13)) (.double 7 12 14 17 14 17 12)) (.double 7 10 14 17 14 17 10)) (.double 5 9 16 17 16 17 9)) (.double 5 11 16 17 16 17 11)) (.double 6 8 15 17 15 17 8)) (by decide +kernel)

private theorem sector0placement0aabbbaaaaba_excluded : Excluded (pack [266] [161] [84, 98, 140, 266] [273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 4 sector0placement0aabbbaaaabaa_excluded sector0placement0aabbbaaaabab_excluded

private theorem sector0placement0aabbbaaaabbaa_excluded : Excluded (pack [266] [161] [161, 273] [273] [84, 98, 161, 273] [84, 98, 140, 266]) :=
  verify_sound (cert := .split 2 4 (.split 4 2 (.split 4 7 (.split 5 4 (.split 5 8 (.split 4 0 (.split 5 1 (.double 5 12 16 9 14 9 11) (.double 8 11 15 17 15 17 11)) (.split 5 1 (.double 5 8 12 11 14 9 14) (.double 5 8 15 11 14 9 11))) (.double 6 13 16 17 16 17 13)) (.double 7 12 15 17 15 17 12)) (.double 7 10 15 17 15 17 10)) (.double 6 8 16 17 16 17 8)) (.split 4 1 (.split 4 8 (.split 5 5 (.split 5 7 (.split 4 0 (.split 5 1 (.double 8 11 16 17 16 17 11) (.double 5 12 15 9 14 9 11)) (.split 5 1 (.double 5 8 16 11 14 9 11) (.double 5 8 12 11 14 9 14))) (.double 6 13 15 17 15 17 13)) (.double 7 12 16 17 16 17 12)) (.double 7 10 16 17 16 17 10)) (.double 6 8 15 17 15 17 8))) (by decide +kernel)

private theorem sector0placement0aabbbaaaabbab_excluded : Excluded (pack [266] [161] [161, 273] [273] [84, 98, 161, 273] [161, 273]) :=
  verify_sound (cert := .double 5 11 14 17 14 17 11) (by decide +kernel)

private theorem sector0placement0aabbbaaaabba_excluded : Excluded (pack [266] [161] [161, 273] [273] [84, 98, 161, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 0 sector0placement0aabbbaaaabbaa_excluded sector0placement0aabbbaaaabbab_excluded

private theorem sector0placement0aabbbaaaabbb_excluded : Excluded (pack [266] [161] [161, 273] [273] [140, 266] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 9 14 17 14 17 9) (by decide +kernel)

private theorem sector0placement0aabbbaaaabb_excluded : Excluded (pack [266] [161] [161, 273] [273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 3 sector0placement0aabbbaaaabba_excluded sector0placement0aabbbaaaabbb_excluded

private theorem sector0placement0aabbbaaaab_excluded : Excluded (pack [266] [161] [84, 98, 140, 161, 266, 273] [273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector0placement0aabbbaaaaba_excluded sector0placement0aabbbaaaabb_excluded

private theorem sector0placement0aabbbaaaa_excluded : Excluded (pack [266] [161] [84, 98, 140, 161, 266, 273] [98, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 0 sector0placement0aabbbaaaaa_excluded sector0placement0aabbbaaaab_excluded

private theorem sector0placement0aabbbaaab_excluded : Excluded (pack [266] [161] [84, 98, 140, 161, 266, 273] [161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 7 10 12 17 12 17 10) (by decide +kernel)

private theorem sector0placement0aabbbaaa_excluded : Excluded (pack [266] [161] [84, 98, 140, 161, 266, 273] [98, 161, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 7 sector0placement0aabbbaaaa_excluded sector0placement0aabbbaaab_excluded

private theorem sector0placement0aabbbaab_excluded : Excluded (pack [266] [161] [84, 98, 140, 161, 266, 273] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 6 8 13 17 13 17 8) (by decide +kernel)

private theorem sector0placement0aabbbaa_excluded : Excluded (pack [266] [161] [84, 98, 140, 161, 266, 273] [84, 98, 161, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 2 sector0placement0aabbbaaa_excluded sector0placement0aabbbaab_excluded

private theorem sector0placement0aabbbabaaaaaa_excluded : Excluded (pack [266] [273] [140] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 0 (.split 5 2 (.split 4 5 (.split 4 7 (.split 5 3 (.split 5 7 (.split 4 1 (.split 5 0 (.double 5 12 15 9 16 9 11) (.double 8 13 16 17 16 17 13)) (.split 5 0 (.double 5 10 12 11 16 9 16) (.double 5 10 14 11 16 9 11))) (.double 7 13 15 17 15 17 13)) (.double 6 12 14 17 14 17 12)) (.double 7 10 15 17 15 17 10)) (.double 5 9 16 17 16 17 9)) (.double 5 11 16 17 16 17 11)) (.double 6 8 14 17 14 17 8)) (by decide +kernel)

private theorem sector0placement0aabbbabaaaaabaa_excluded : Excluded (pack [266] [273] [98, 266] [84] [98, 140, 161, 266] [84, 140, 161, 273]) :=
  verify_sound (cert := .split 2 3 (.split 4 2 (.split 4 6 (.split 5 5 (.split 5 6 (.split 4 0 (.split 5 0 (.double 8 13 15 17 15 17 13) (.double 5 12 14 9 15 9 11)) (.split 5 0 (.double 5 10 16 11 15 9 11) (.double 5 10 12 11 15 9 15))) (.double 7 13 14 17 14 17 13)) (.double 6 12 16 17 16 17 12)) (.double 7 10 14 17 14 17 10)) (.double 6 8 16 17 16 17 8)) (.split 4 0 (.split 4 8 (.split 5 3 (.split 5 8 (.split 4 1 (.split 5 0 (.double 5 10 12 11 15 9 15) (.double 5 10 14 11 15 9 11)) (.split 5 0 (.double 5 12 16 9 15 9 11) (.double 8 13 15 17 15 17 13))) (.double 7 13 16 17 16 17 13)) (.double 6 12 14 17 14 17 12)) (.double 7 10 16 17 16 17 10)) (.double 6 8 14 17 14 17 8))) (by decide +kernel)

private theorem sector0placement0aabbbabaaaaabab_excluded : Excluded (pack [266] [273] [98, 266] [84] [98, 140, 161, 266] [98, 266]) :=
  verify_sound (cert := .double 5 11 15 17 15 17 11) (by decide +kernel)

private theorem sector0placement0aabbbabaaaaaba_excluded : Excluded (pack [266] [273] [98, 266] [84] [98, 140, 161, 266] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 1 sector0placement0aabbbabaaaaabaa_excluded sector0placement0aabbbabaaaaabab_excluded

private theorem sector0placement0aabbbabaaaaabb_excluded : Excluded (pack [266] [273] [98, 266] [84] [84, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 9 15 17 15 17 9) (by decide +kernel)

private theorem sector0placement0aabbbabaaaaab_excluded : Excluded (pack [266] [273] [98, 266] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 4 sector0placement0aabbbabaaaaaba_excluded sector0placement0aabbbabaaaaabb_excluded

private theorem sector0placement0aabbbabaaaaa_excluded : Excluded (pack [266] [273] [98, 140, 266] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 1 sector0placement0aabbbabaaaaaa_excluded sector0placement0aabbbabaaaaab_excluded

private theorem sector0placement0aabbbabaaaab_excluded : Excluded (pack [266] [273] [84] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 1 (.split 5 2 (.split 4 5 (.split 4 6 (.split 5 4 (.split 5 6 (.split 4 0 (.split 5 0 (.double 8 13 16 17 16 17 13) (.double 5 12 14 9 16 9 11)) (.split 5 0 (.double 5 10 15 11 16 9 11) (.double 5 10 12 11 16 9 16))) (.double 7 13 14 17 14 17 13)) (.double 6 12 15 17 15 17 12)) (.double 7 10 14 17 14 17 10)) (.double 5 9 16 17 16 17 9)) (.double 5 11 16 17 16 17 11)) (.double 6 8 15 17 15 17 8)) (by decide +kernel)

private theorem sector0placement0aabbbabaaaa_excluded : Excluded (pack [266] [273] [84, 98, 140, 266] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 4 sector0placement0aabbbabaaaaa_excluded sector0placement0aabbbabaaaab_excluded

private theorem sector0placement0aabbbabaaabaa_excluded : Excluded (pack [266] [273] [161, 273] [84] [84, 98, 161, 273] [84, 98, 140, 266]) :=
  verify_sound (cert := .split 2 4 (.split 4 2 (.split 4 7 (.split 5 5 (.split 5 7 (.split 4 0 (.split 5 1 (.double 5 10 16 11 14 9 11) (.double 5 10 12 11 14 9 14)) (.split 5 1 (.double 8 13 14 17 14 17 13) (.double 5 12 15 9 14 9 11))) (.double 7 13 15 17 15 17 13)) (.double 6 12 16 17 16 17 12)) (.double 7 10 15 17 15 17 10)) (.double 6 8 16 17 16 17 8)) (.split 4 1 (.split 4 8 (.split 5 4 (.split 5 8 (.split 4 0 (.split 5 1 (.double 5 10 12 11 14 9 14) (.double 5 10 15 11 14 9 11)) (.split 5 1 (.double 5 12 16 9 14 9 11) (.double 8 13 14 17 14 17 13))) (.double 7 13 16 17 16 17 13)) (.double 6 12 15 17 15 17 12)) (.double 7 10 16 17 16 17 10)) (.double 6 8 15 17 15 17 8))) (by decide +kernel)

private theorem sector0placement0aabbbabaaabab_excluded : Excluded (pack [266] [273] [161, 273] [84] [84, 98, 161, 273] [161, 273]) :=
  verify_sound (cert := .double 5 11 14 17 14 17 11) (by decide +kernel)

private theorem sector0placement0aabbbabaaaba_excluded : Excluded (pack [266] [273] [161, 273] [84] [84, 98, 161, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 0 sector0placement0aabbbabaaabaa_excluded sector0placement0aabbbabaaabab_excluded

private theorem sector0placement0aabbbabaaabb_excluded : Excluded (pack [266] [273] [161, 273] [84] [140, 266] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 9 14 17 14 17 9) (by decide +kernel)

private theorem sector0placement0aabbbabaaab_excluded : Excluded (pack [266] [273] [161, 273] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 3 sector0placement0aabbbabaaaba_excluded sector0placement0aabbbabaaabb_excluded

private theorem sector0placement0aabbbabaaa_excluded : Excluded (pack [266] [273] [84, 98, 140, 161, 266, 273] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector0placement0aabbbabaaaa_excluded sector0placement0aabbbabaaab_excluded

private theorem sector0placement0aabbbabaabaaa_excluded : Excluded (pack [266] [273] [140] [161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 0 (.split 5 2 (.split 4 5 (.split 4 7 (.split 5 3 (.split 5 7 (.split 4 1 (.split 5 0 (.double 5 8 15 11 16 9 11) (.double 5 8 13 11 16 9 16)) (.split 5 0 (.double 8 11 15 17 15 17 11) (.double 5 13 14 9 16 9 11))) (.double 7 13 15 17 15 17 13)) (.double 6 12 14 17 14 17 12)) (.double 7 10 15 17 15 17 10)) (.double 5 9 16 17 16 17 9)) (.double 5 11 16 17 16 17 11)) (.double 6 8 14 17 14 17 8)) (by decide +kernel)

private theorem sector0placement0aabbbabaabaabaa_excluded : Excluded (pack [266] [273] [98, 266] [161] [98, 140, 161, 266] [84, 140, 161, 273]) :=
  verify_sound (cert := .split 2 3 (.split 4 2 (.split 4 6 (.split 5 5 (.split 5 6 (.split 4 0 (.split 5 0 (.double 5 8 13 11 15 9 15) (.double 5 8 14 11 15 9 11)) (.split 5 0 (.double 5 13 16 9 15 9 11) (.double 8 11 14 17 14 17 11))) (.double 7 13 14 17 14 17 13)) (.double 6 12 16 17 16 17 12)) (.double 7 10 14 17 14 17 10)) (.double 6 8 16 17 16 17 8)) (.split 4 0 (.split 4 8 (.split 5 3 (.split 5 8 (.split 4 1 (.split 5 0 (.double 8 11 16 17 16 17 11) (.double 5 13 14 9 15 9 11)) (.split 5 0 (.double 5 8 16 11 15 9 11) (.double 5 8 13 11 15 9 15))) (.double 7 13 16 17 16 17 13)) (.double 6 12 14 17 14 17 12)) (.double 7 10 16 17 16 17 10)) (.double 6 8 14 17 14 17 8))) (by decide +kernel)

private theorem sector0placement0aabbbabaabaabab_excluded : Excluded (pack [266] [273] [98, 266] [161] [98, 140, 161, 266] [98, 266]) :=
  verify_sound (cert := .double 5 11 15 17 15 17 11) (by decide +kernel)

private theorem sector0placement0aabbbabaabaaba_excluded : Excluded (pack [266] [273] [98, 266] [161] [98, 140, 161, 266] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 1 sector0placement0aabbbabaabaabaa_excluded sector0placement0aabbbabaabaabab_excluded

private theorem sector0placement0aabbbabaabaabb_excluded : Excluded (pack [266] [273] [98, 266] [161] [84, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 9 15 17 15 17 9) (by decide +kernel)

private theorem sector0placement0aabbbabaabaab_excluded : Excluded (pack [266] [273] [98, 266] [161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 4 sector0placement0aabbbabaabaaba_excluded sector0placement0aabbbabaabaabb_excluded

private theorem sector0placement0aabbbabaabaa_excluded : Excluded (pack [266] [273] [98, 140, 266] [161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 1 sector0placement0aabbbabaabaaa_excluded sector0placement0aabbbabaabaab_excluded

private theorem sector0placement0aabbbabaabab_excluded : Excluded (pack [266] [273] [84] [161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 1 (.split 5 2 (.split 4 5 (.split 4 6 (.split 5 4 (.split 5 6 (.split 4 0 (.split 5 0 (.double 5 8 13 11 16 9 16) (.double 5 8 14 11 16 9 11)) (.split 5 0 (.double 5 13 15 9 16 9 11) (.double 8 11 14 17 14 17 11))) (.double 7 13 14 17 14 17 13)) (.double 6 12 15 17 15 17 12)) (.double 7 10 14 17 14 17 10)) (.double 5 9 16 17 16 17 9)) (.double 5 11 16 17 16 17 11)) (.double 6 8 15 17 15 17 8)) (by decide +kernel)

private theorem sector0placement0aabbbabaaba_excluded : Excluded (pack [266] [273] [84, 98, 140, 266] [161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 4 sector0placement0aabbbabaabaa_excluded sector0placement0aabbbabaabab_excluded

private theorem sector0placement0aabbbabaabbaa_excluded : Excluded (pack [266] [273] [161, 273] [161] [84, 98, 161, 273] [84, 98, 140, 266]) :=
  verify_sound (cert := .split 2 4 (.split 4 2 (.split 4 7 (.split 5 5 (.split 5 7 (.split 4 0 (.split 5 1 (.double 5 13 16 9 14 9 11) (.double 8 11 15 17 15 17 11)) (.split 5 1 (.double 5 8 13 11 14 9 14) (.double 5 8 15 11 14 9 11))) (.double 7 13 15 17 15 17 13)) (.double 6 12 16 17 16 17 12)) (.double 7 10 15 17 15 17 10)) (.double 6 8 16 17 16 17 8)) (.split 4 1 (.split 4 8 (.split 5 4 (.split 5 8 (.split 4 0 (.split 5 1 (.double 8 11 16 17 16 17 11) (.double 5 13 15 9 14 9 11)) (.split 5 1 (.double 5 8 16 11 14 9 11) (.double 5 8 13 11 14 9 14))) (.double 7 13 16 17 16 17 13)) (.double 6 12 15 17 15 17 12)) (.double 7 10 16 17 16 17 10)) (.double 6 8 15 17 15 17 8))) (by decide +kernel)

private theorem sector0placement0aabbbabaabbab_excluded : Excluded (pack [266] [273] [161, 273] [161] [84, 98, 161, 273] [161, 273]) :=
  verify_sound (cert := .double 5 11 14 17 14 17 11) (by decide +kernel)

private theorem sector0placement0aabbbabaabba_excluded : Excluded (pack [266] [273] [161, 273] [161] [84, 98, 161, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 0 sector0placement0aabbbabaabbaa_excluded sector0placement0aabbbabaabbab_excluded

private theorem sector0placement0aabbbabaabbb_excluded : Excluded (pack [266] [273] [161, 273] [161] [140, 266] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 9 14 17 14 17 9) (by decide +kernel)

private theorem sector0placement0aabbbabaabb_excluded : Excluded (pack [266] [273] [161, 273] [161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 3 sector0placement0aabbbabaabba_excluded sector0placement0aabbbabaabbb_excluded

private theorem sector0placement0aabbbabaab_excluded : Excluded (pack [266] [273] [84, 98, 140, 161, 266, 273] [161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector0placement0aabbbabaaba_excluded sector0placement0aabbbabaabb_excluded

private theorem sector0placement0aabbbabaa_excluded : Excluded (pack [266] [273] [84, 98, 140, 161, 266, 273] [84, 161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 0 sector0placement0aabbbabaaa_excluded sector0placement0aabbbabaab_excluded

private theorem sector0placement0aabbbabab_excluded : Excluded (pack [266] [273] [84, 98, 140, 161, 266, 273] [273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 7 10 13 17 13 17 10) (by decide +kernel)

private theorem sector0placement0aabbbaba_excluded : Excluded (pack [266] [273] [84, 98, 140, 161, 266, 273] [84, 161, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 8 sector0placement0aabbbabaa_excluded sector0placement0aabbbabab_excluded

private theorem sector0placement0aabbbabb_excluded : Excluded (pack [266] [273] [84, 98, 140, 161, 266, 273] [98] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 6 8 12 17 12 17 8) (by decide +kernel)

private theorem sector0placement0aabbbab_excluded : Excluded (pack [266] [273] [84, 98, 140, 161, 266, 273] [84, 98, 161, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 1 sector0placement0aabbbaba_excluded sector0placement0aabbbabb_excluded

private theorem sector0placement0aabbba_excluded : Excluded (pack [266] [161, 273] [84, 98, 140, 161, 266, 273] [84, 98, 161, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 1 4 sector0placement0aabbbaa_excluded sector0placement0aabbbab_excluded

private theorem sector0placement0aabbbb_excluded : Excluded (pack [266] [161, 273] [84, 98, 140, 161, 266, 273] [140, 266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 9 11 17 11 17 9) (by decide +kernel)

private theorem sector0placement0aabbb_excluded : Excluded (pack [266] [161, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 3 sector0placement0aabbba_excluded sector0placement0aabbbb_excluded

private theorem sector0placement0aabb_excluded : Excluded (pack [266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 1 0 sector0placement0aabba_excluded sector0placement0aabbb_excluded

private theorem sector0placement0aab_excluded : Excluded (pack [98, 266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 0 3 sector0placement0aaba_excluded sector0placement0aabb_excluded

private theorem sector0placement0aa_excluded : Excluded (pack [98, 140, 266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 0 1 sector0placement0aaa_excluded sector0placement0aab_excluded

private theorem sector0placement0abaaaaaaaaaa_excluded : Excluded (pack [84] [140] [140] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 1 (.split 5 0 (.split 4 3 (.split 4 8 (.split 5 4 (.split 5 8 (.split 4 0 (.split 5 1 (.double 5 8 11 13 16 10 16) (.double 5 8 14 13 16 10 13)) (.split 5 1 (.double 5 11 15 10 16 10 13) (.double 8 13 14 17 14 17 13))) (.double 5 13 16 17 16 17 13)) (.double 7 12 15 17 15 17 12)) (.double 5 10 16 17 16 17 10)) (.double 6 9 14 17 14 17 9)) (.double 6 11 14 17 14 17 11)) (.double 7 8 15 17 15 17 8)) (by decide +kernel)

private theorem sector0placement0abaaaaaaaaabaa_excluded : Excluded (pack [84] [140] [98, 266] [84] [84, 98, 266, 273] [84, 98, 266, 273]) :=
  verify_sound (cert := .split 2 3 (.split 4 0 (.split 4 5 (.split 5 2 (.split 5 3 (.split 4 1 (.split 5 0 (.double 5 11 14 10 15 10 13) (.double 8 13 16 17 16 17 13)) (.split 5 0 (.double 5 8 11 13 15 10 15) (.double 5 8 16 13 15 10 13))) (.double 7 12 14 17 14 17 12)) (.double 6 11 16 17 16 17 11)) (.double 6 9 16 17 16 17 9)) (.double 7 8 14 17 14 17 8)) (.split 4 2 (.split 4 3 (.split 5 0 (.split 5 5 (.split 4 0 (.split 5 1 (.double 5 8 14 13 15 10 13) (.double 5 8 11 13 15 10 15)) (.split 5 1 (.double 8 13 14 17 14 17 13) (.double 5 11 16 10 15 10 13))) (.double 7 12 16 17 16 17 12)) (.double 6 11 14 17 14 17 11)) (.double 6 9 14 17 14 17 9)) (.double 7 8 16 17 16 17 8))) (by decide +kernel)

private theorem sector0placement0abaaaaaaaaabab_excluded : Excluded (pack [84] [140] [98, 266] [84] [84, 98, 266, 273] [140, 161]) :=
  verify_sound (cert := .double 5 13 15 17 15 17 13) (by decide +kernel)

private theorem sector0placement0abaaaaaaaaaba_excluded : Excluded (pack [84] [140] [98, 266] [84] [84, 98, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 7 sector0placement0abaaaaaaaaabaa_excluded sector0placement0abaaaaaaaaabab_excluded

private theorem sector0placement0abaaaaaaaaabb_excluded : Excluded (pack [84] [140] [98, 266] [84] [140, 161] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 10 15 17 15 17 10) (by decide +kernel)

private theorem sector0placement0abaaaaaaaaab_excluded : Excluded (pack [84] [140] [98, 266] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 7 sector0placement0abaaaaaaaaaba_excluded sector0placement0abaaaaaaaaabb_excluded

private theorem sector0placement0abaaaaaaaaa_excluded : Excluded (pack [84] [140] [98, 140, 266] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 1 sector0placement0abaaaaaaaaaa_excluded sector0placement0abaaaaaaaaab_excluded

private theorem sector0placement0abaaaaaaaab_excluded : Excluded (pack [84] [140] [84] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 0 (.split 5 1 (.split 4 4 (.split 4 8 (.split 5 3 (.split 5 8 (.split 4 1 (.split 5 0 (.double 5 8 11 13 16 10 16) (.double 5 8 15 13 16 10 13)) (.split 5 0 (.double 5 11 14 10 16 10 13) (.double 8 13 15 17 15 17 13))) (.double 5 13 16 17 16 17 13)) (.double 7 12 14 17 14 17 12)) (.double 5 10 16 17 16 17 10)) (.double 6 9 15 17 15 17 9)) (.double 6 11 15 17 15 17 11)) (.double 7 8 14 17 14 17 8)) (by decide +kernel)

private theorem sector0placement0abaaaaaaaa_excluded : Excluded (pack [84] [140] [84, 98, 140, 266] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 4 sector0placement0abaaaaaaaaa_excluded sector0placement0abaaaaaaaab_excluded

private theorem sector0placement0abaaaaaaabaa_excluded : Excluded (pack [84] [140] [161, 273] [84] [140, 161, 266, 273] [140, 161, 266, 273]) :=
  verify_sound (cert := .split 2 4 (.split 4 1 (.split 4 5 (.split 5 2 (.split 5 4 (.split 4 0 (.split 5 0 (.double 8 13 16 17 16 17 13) (.double 5 11 15 10 14 10 13)) (.split 5 0 (.double 5 8 16 13 14 10 13) (.double 5 8 11 13 14 10 14))) (.double 7 12 15 17 15 17 12)) (.double 6 11 16 17 16 17 11)) (.double 6 9 16 17 16 17 9)) (.double 7 8 15 17 15 17 8)) (.split 4 2 (.split 4 4 (.split 5 1 (.split 5 5 (.split 4 0 (.split 5 0 (.double 8 13 15 17 15 17 13) (.double 5 11 16 10 14 10 13)) (.split 5 0 (.double 5 8 15 13 14 10 13) (.double 5 8 11 13 14 10 14))) (.double 7 12 16 17 16 17 12)) (.double 6 11 15 17 15 17 11)) (.double 6 9 15 17 15 17 9)) (.double 7 8 16 17 16 17 8))) (by decide +kernel)

private theorem sector0placement0abaaaaaaabab_excluded : Excluded (pack [84] [140] [161, 273] [84] [140, 161, 266, 273] [84, 98]) :=
  verify_sound (cert := .double 5 13 14 17 14 17 13) (by decide +kernel)

private theorem sector0placement0abaaaaaaaba_excluded : Excluded (pack [84] [140] [161, 273] [84] [140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 6 sector0placement0abaaaaaaabaa_excluded sector0placement0abaaaaaaabab_excluded

private theorem sector0placement0abaaaaaaabb_excluded : Excluded (pack [84] [140] [161, 273] [84] [84, 98] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 10 14 17 14 17 10) (by decide +kernel)

private theorem sector0placement0abaaaaaaab_excluded : Excluded (pack [84] [140] [161, 273] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 6 sector0placement0abaaaaaaaba_excluded sector0placement0abaaaaaaabb_excluded

private theorem sector0placement0abaaaaaaa_excluded : Excluded (pack [84] [140] [84, 98, 140, 161, 266, 273] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector0placement0abaaaaaaaa_excluded sector0placement0abaaaaaaab_excluded

private theorem sector0placement0abaaaaaabaaa_excluded : Excluded (pack [84] [140] [140] [161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 1 (.split 5 0 (.split 4 3 (.split 4 8 (.split 5 4 (.split 5 8 (.split 4 0 (.split 5 1 (.double 8 11 16 17 16 17 11) (.double 5 12 14 10 16 10 13)) (.split 5 1 (.double 5 9 15 13 16 10 13) (.double 5 9 12 13 16 10 16))) (.double 5 13 16 17 16 17 13)) (.double 7 12 15 17 15 17 12)) (.double 5 10 16 17 16 17 10)) (.double 6 9 14 17 14 17 9)) (.double 6 11 14 17 14 17 11)) (.double 7 8 15 17 15 17 8)) (by decide +kernel)

private theorem sector0placement0abaaaaaabaabaa_excluded : Excluded (pack [84] [140] [98, 266] [161] [84, 98, 266, 273] [84, 98, 266, 273]) :=
  verify_sound (cert := .split 2 3 (.split 4 0 (.split 4 5 (.split 5 2 (.split 5 3 (.split 4 1 (.split 5 0 (.double 5 9 14 13 15 10 13) (.double 5 9 12 13 15 10 15)) (.split 5 0 (.double 8 11 15 17 15 17 11) (.double 5 12 16 10 15 10 13))) (.double 7 12 14 17 14 17 12)) (.double 6 11 16 17 16 17 11)) (.double 6 9 16 17 16 17 9)) (.double 7 8 14 17 14 17 8)) (.split 4 2 (.split 4 3 (.split 5 0 (.split 5 5 (.split 4 0 (.split 5 1 (.double 5 12 14 10 15 10 13) (.double 8 11 15 17 15 17 11)) (.split 5 1 (.double 5 9 12 13 15 10 15) (.double 5 9 16 13 15 10 13))) (.double 7 12 16 17 16 17 12)) (.double 6 11 14 17 14 17 11)) (.double 6 9 14 17 14 17 9)) (.double 7 8 16 17 16 17 8))) (by decide +kernel)

private theorem sector0placement0abaaaaaabaabab_excluded : Excluded (pack [84] [140] [98, 266] [161] [84, 98, 266, 273] [140, 161]) :=
  verify_sound (cert := .double 5 13 15 17 15 17 13) (by decide +kernel)

private theorem sector0placement0abaaaaaabaaba_excluded : Excluded (pack [84] [140] [98, 266] [161] [84, 98, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 7 sector0placement0abaaaaaabaabaa_excluded sector0placement0abaaaaaabaabab_excluded

private theorem sector0placement0abaaaaaabaabb_excluded : Excluded (pack [84] [140] [98, 266] [161] [140, 161] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 10 15 17 15 17 10) (by decide +kernel)

private theorem sector0placement0abaaaaaabaab_excluded : Excluded (pack [84] [140] [98, 266] [161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 7 sector0placement0abaaaaaabaaba_excluded sector0placement0abaaaaaabaabb_excluded

private theorem sector0placement0abaaaaaabaa_excluded : Excluded (pack [84] [140] [98, 140, 266] [161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 1 sector0placement0abaaaaaabaaa_excluded sector0placement0abaaaaaabaab_excluded

private theorem sector0placement0abaaaaaabab_excluded : Excluded (pack [84] [140] [84] [161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 0 (.split 5 1 (.split 4 4 (.split 4 8 (.split 5 3 (.split 5 8 (.split 4 1 (.split 5 0 (.double 8 11 16 17 16 17 11) (.double 5 12 15 10 16 10 13)) (.split 5 0 (.double 5 9 14 13 16 10 13) (.double 5 9 12 13 16 10 16))) (.double 5 13 16 17 16 17 13)) (.double 7 12 14 17 14 17 12)) (.double 5 10 16 17 16 17 10)) (.double 6 9 15 17 15 17 9)) (.double 6 11 15 17 15 17 11)) (.double 7 8 14 17 14 17 8)) (by decide +kernel)

private theorem sector0placement0abaaaaaaba_excluded : Excluded (pack [84] [140] [84, 98, 140, 266] [161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 4 sector0placement0abaaaaaabaa_excluded sector0placement0abaaaaaabab_excluded

private theorem sector0placement0abaaaaaabbaa_excluded : Excluded (pack [84] [140] [161, 273] [161] [140, 161, 266, 273] [140, 161, 266, 273]) :=
  verify_sound (cert := .split 2 4 (.split 4 1 (.split 4 5 (.split 5 2 (.split 5 4 (.split 4 0 (.split 5 0 (.double 5 9 12 13 14 10 14) (.double 5 9 15 13 14 10 13)) (.split 5 0 (.double 5 12 16 10 14 10 13) (.double 8 11 14 17 14 17 11))) (.double 7 12 15 17 15 17 12)) (.double 6 11 16 17 16 17 11)) (.double 6 9 16 17 16 17 9)) (.double 7 8 15 17 15 17 8)) (.split 4 2 (.split 4 4 (.split 5 1 (.split 5 5 (.split 4 0 (.split 5 0 (.double 5 9 12 13 14 10 14) (.double 5 9 16 13 14 10 13)) (.split 5 0 (.double 5 12 15 10 14 10 13) (.double 8 11 14 17 14 17 11))) (.double 7 12 16 17 16 17 12)) (.double 6 11 15 17 15 17 11)) (.double 6 9 15 17 15 17 9)) (.double 7 8 16 17 16 17 8))) (by decide +kernel)

private theorem sector0placement0abaaaaaabbab_excluded : Excluded (pack [84] [140] [161, 273] [161] [140, 161, 266, 273] [84, 98]) :=
  verify_sound (cert := .double 5 13 14 17 14 17 13) (by decide +kernel)

private theorem sector0placement0abaaaaaabba_excluded : Excluded (pack [84] [140] [161, 273] [161] [140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 6 sector0placement0abaaaaaabbaa_excluded sector0placement0abaaaaaabbab_excluded

private theorem sector0placement0abaaaaaabbb_excluded : Excluded (pack [84] [140] [161, 273] [161] [84, 98] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 10 14 17 14 17 10) (by decide +kernel)

private theorem sector0placement0abaaaaaabb_excluded : Excluded (pack [84] [140] [161, 273] [161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 6 sector0placement0abaaaaaabba_excluded sector0placement0abaaaaaabbb_excluded

private theorem sector0placement0abaaaaaab_excluded : Excluded (pack [84] [140] [84, 98, 140, 161, 266, 273] [161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector0placement0abaaaaaaba_excluded sector0placement0abaaaaaabb_excluded

private theorem sector0placement0abaaaaaa_excluded : Excluded (pack [84] [140] [84, 98, 140, 161, 266, 273] [84, 161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 0 sector0placement0abaaaaaaa_excluded sector0placement0abaaaaaab_excluded

private theorem sector0placement0abaaaaab_excluded : Excluded (pack [84] [140] [84, 98, 140, 161, 266, 273] [273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 10 13 17 13 17 10) (by decide +kernel)

private theorem sector0placement0abaaaaa_excluded : Excluded (pack [84] [140] [84, 98, 140, 161, 266, 273] [84, 161, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 8 sector0placement0abaaaaaa_excluded sector0placement0abaaaaab_excluded

private theorem sector0placement0abaaaab_excluded : Excluded (pack [84] [140] [84, 98, 140, 161, 266, 273] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 6 9 11 17 11 17 9) (by decide +kernel)

private theorem sector0placement0abaaaa_excluded : Excluded (pack [84] [140] [84, 98, 140, 161, 266, 273] [84, 140, 161, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 3 sector0placement0abaaaaa_excluded sector0placement0abaaaab_excluded

private theorem sector0placement0abaaab_excluded : Excluded (pack [84] [140] [84, 98, 140, 161, 266, 273] [98, 266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 7 8 12 17 12 17 8) (by decide +kernel)

private theorem sector0placement0abaaa_excluded : Excluded (pack [84] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 1 sector0placement0abaaaa_excluded sector0placement0abaaab_excluded

private theorem sector0placement0abaabaaaaaaaa_excluded : Excluded (pack [84] [98] [140] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 1 (.split 5 1 (.split 4 3 (.split 4 8 (.split 5 5 (.split 5 6 (.split 4 0 (.split 5 0 (.double 5 11 14 10 16 10 12) (.double 8 13 16 17 16 17 13)) (.split 5 0 (.double 5 9 11 12 16 10 16) (.double 5 9 15 12 16 10 12))) (.double 6 13 14 17 14 17 13)) (.double 5 12 16 17 16 17 12)) (.double 5 10 16 17 16 17 10)) (.double 6 9 14 17 14 17 9)) (.double 7 11 15 17 15 17 11)) (.double 7 8 15 17 15 17 8)) (by decide +kernel)

private theorem sector0placement0abaabaaaaaaabaa_excluded : Excluded (pack [84] [98] [98, 266] [84] [84, 98, 266, 273] [98, 140, 161, 266]) :=
  verify_sound (cert := .split 2 3 (.split 4 0 (.split 4 5 (.split 5 0 (.split 5 8 (.split 4 1 (.split 5 1 (.double 5 9 14 12 15 10 12) (.double 5 9 11 12 15 10 15)) (.split 5 1 (.double 8 13 15 17 15 17 13) (.double 5 11 16 10 15 10 12))) (.double 6 13 16 17 16 17 13)) (.double 7 11 14 17 14 17 11)) (.double 6 9 16 17 16 17 9)) (.double 7 8 14 17 14 17 8)) (.split 4 2 (.split 4 3 (.split 5 2 (.split 5 6 (.split 4 0 (.split 5 0 (.double 5 11 14 10 15 10 12) (.double 8 13 15 17 15 17 13)) (.split 5 0 (.double 5 9 11 12 15 10 15) (.double 5 9 16 12 15 10 12))) (.double 6 13 14 17 14 17 13)) (.double 7 11 16 17 16 17 11)) (.double 6 9 14 17 14 17 9)) (.double 7 8 16 17 16 17 8))) (by decide +kernel)

private theorem sector0placement0abaabaaaaaaabab_excluded : Excluded (pack [84] [98] [98, 266] [84] [84, 98, 266, 273] [84, 273]) :=
  verify_sound (cert := .double 5 12 15 17 15 17 12) (by decide +kernel)

private theorem sector0placement0abaabaaaaaaaba_excluded : Excluded (pack [84] [98] [98, 266] [84] [84, 98, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 4 sector0placement0abaabaaaaaaabaa_excluded sector0placement0abaabaaaaaaabab_excluded

private theorem sector0placement0abaabaaaaaaabb_excluded : Excluded (pack [84] [98] [98, 266] [84] [140, 161] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 10 15 17 15 17 10) (by decide +kernel)

private theorem sector0placement0abaabaaaaaaab_excluded : Excluded (pack [84] [98] [98, 266] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 7 sector0placement0abaabaaaaaaaba_excluded sector0placement0abaabaaaaaaabb_excluded

private theorem sector0placement0abaabaaaaaaa_excluded : Excluded (pack [84] [98] [98, 140, 266] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 1 sector0placement0abaabaaaaaaaa_excluded sector0placement0abaabaaaaaaab_excluded

private theorem sector0placement0abaabaaaaaab_excluded : Excluded (pack [84] [98] [84] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 0 (.split 5 0 (.split 4 4 (.split 4 8 (.split 5 5 (.split 5 7 (.split 4 1 (.split 5 1 (.double 5 11 15 10 16 10 12) (.double 8 13 16 17 16 17 13)) (.split 5 1 (.double 5 9 11 12 16 10 16) (.double 5 9 14 12 16 10 12))) (.double 6 13 15 17 15 17 13)) (.double 5 12 16 17 16 17 12)) (.double 5 10 16 17 16 17 10)) (.double 6 9 15 17 15 17 9)) (.double 7 11 14 17 14 17 11)) (.double 7 8 14 17 14 17 8)) (by decide +kernel)

private theorem sector0placement0abaabaaaaaa_excluded : Excluded (pack [84] [98] [84, 98, 140, 266] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 4 sector0placement0abaabaaaaaaa_excluded sector0placement0abaabaaaaaab_excluded

private theorem sector0placement0abaabaaaaabaa_excluded : Excluded (pack [84] [98] [161, 273] [84] [140, 161, 266, 273] [84, 98, 161, 273]) :=
  verify_sound (cert := .split 2 4 (.split 4 1 (.split 4 5 (.split 5 1 (.split 5 8 (.split 4 0 (.split 5 0 (.double 5 9 15 12 14 10 12) (.double 5 9 11 12 14 10 14)) (.split 5 0 (.double 8 13 14 17 14 17 13) (.double 5 11 16 10 14 10 12))) (.double 6 13 16 17 16 17 13)) (.double 7 11 15 17 15 17 11)) (.double 6 9 16 17 16 17 9)) (.double 7 8 15 17 15 17 8)) (.split 4 2 (.split 4 4 (.split 5 2 (.split 5 7 (.split 4 0 (.split 5 0 (.double 5 9 16 12 14 10 12) (.double 5 9 11 12 14 10 14)) (.split 5 0 (.double 8 13 14 17 14 17 13) (.double 5 11 15 10 14 10 12))) (.double 6 13 15 17 15 17 13)) (.double 7 11 16 17 16 17 11)) (.double 6 9 15 17 15 17 9)) (.double 7 8 16 17 16 17 8))) (by decide +kernel)

private theorem sector0placement0abaabaaaaabab_excluded : Excluded (pack [84] [98] [161, 273] [84] [140, 161, 266, 273] [140, 266]) :=
  verify_sound (cert := .double 5 12 14 17 14 17 12) (by decide +kernel)

private theorem sector0placement0abaabaaaaaba_excluded : Excluded (pack [84] [98] [161, 273] [84] [140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 3 sector0placement0abaabaaaaabaa_excluded sector0placement0abaabaaaaabab_excluded

private theorem sector0placement0abaabaaaaabb_excluded : Excluded (pack [84] [98] [161, 273] [84] [84, 98] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 10 14 17 14 17 10) (by decide +kernel)

private theorem sector0placement0abaabaaaaab_excluded : Excluded (pack [84] [98] [161, 273] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 6 sector0placement0abaabaaaaaba_excluded sector0placement0abaabaaaaabb_excluded

private theorem sector0placement0abaabaaaaa_excluded : Excluded (pack [84] [98] [84, 98, 140, 161, 266, 273] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector0placement0abaabaaaaaa_excluded sector0placement0abaabaaaaab_excluded

private theorem sector0placement0abaabaaaabaaa_excluded : Excluded (pack [84] [98] [140] [266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 1 (.split 5 1 (.split 4 3 (.split 4 8 (.split 5 5 (.split 5 6 (.split 4 0 (.split 5 0 (.double 5 8 14 12 16 10 12) (.double 5 8 13 12 16 10 16)) (.split 5 0 (.double 8 12 14 17 14 17 12) (.double 5 13 15 10 16 10 12))) (.double 6 13 14 17 14 17 13)) (.double 5 12 16 17 16 17 12)) (.double 5 10 16 17 16 17 10)) (.double 6 9 14 17 14 17 9)) (.double 7 11 15 17 15 17 11)) (.double 7 8 15 17 15 17 8)) (by decide +kernel)

private theorem sector0placement0abaabaaaabaabaa_excluded : Excluded (pack [84] [98] [98, 266] [266] [84, 98, 266, 273] [98, 140, 161, 266]) :=
  verify_sound (cert := .split 2 3 (.split 4 0 (.split 4 5 (.split 5 0 (.split 5 8 (.split 4 1 (.split 5 1 (.double 5 13 14 10 15 10 12) (.double 8 12 16 17 16 17 12)) (.split 5 1 (.double 5 8 13 12 15 10 15) (.double 5 8 16 12 15 10 12))) (.double 6 13 16 17 16 17 13)) (.double 7 11 14 17 14 17 11)) (.double 6 9 16 17 16 17 9)) (.double 7 8 14 17 14 17 8)) (.split 4 2 (.split 4 3 (.split 5 2 (.split 5 6 (.split 4 0 (.split 5 0 (.double 5 8 14 12 15 10 12) (.double 5 8 13 12 15 10 15)) (.split 5 0 (.double 8 12 14 17 14 17 12) (.double 5 13 16 10 15 10 12))) (.double 6 13 14 17 14 17 13)) (.double 7 11 16 17 16 17 11)) (.double 6 9 14 17 14 17 9)) (.double 7 8 16 17 16 17 8))) (by decide +kernel)

private theorem sector0placement0abaabaaaabaabab_excluded : Excluded (pack [84] [98] [98, 266] [266] [84, 98, 266, 273] [84, 273]) :=
  verify_sound (cert := .double 5 12 15 17 15 17 12) (by decide +kernel)

private theorem sector0placement0abaabaaaabaaba_excluded : Excluded (pack [84] [98] [98, 266] [266] [84, 98, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 4 sector0placement0abaabaaaabaabaa_excluded sector0placement0abaabaaaabaabab_excluded

private theorem sector0placement0abaabaaaabaabb_excluded : Excluded (pack [84] [98] [98, 266] [266] [140, 161] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 10 15 17 15 17 10) (by decide +kernel)

private theorem sector0placement0abaabaaaabaab_excluded : Excluded (pack [84] [98] [98, 266] [266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 7 sector0placement0abaabaaaabaaba_excluded sector0placement0abaabaaaabaabb_excluded

private theorem sector0placement0abaabaaaabaa_excluded : Excluded (pack [84] [98] [98, 140, 266] [266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 1 sector0placement0abaabaaaabaaa_excluded sector0placement0abaabaaaabaab_excluded

private theorem sector0placement0abaabaaaabab_excluded : Excluded (pack [84] [98] [84] [266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 0 (.split 5 0 (.split 4 4 (.split 4 8 (.split 5 5 (.split 5 7 (.split 4 1 (.split 5 1 (.double 5 8 15 12 16 10 12) (.double 5 8 13 12 16 10 16)) (.split 5 1 (.double 8 12 15 17 15 17 12) (.double 5 13 14 10 16 10 12))) (.double 6 13 15 17 15 17 13)) (.double 5 12 16 17 16 17 12)) (.double 5 10 16 17 16 17 10)) (.double 6 9 15 17 15 17 9)) (.double 7 11 14 17 14 17 11)) (.double 7 8 14 17 14 17 8)) (by decide +kernel)

private theorem sector0placement0abaabaaaaba_excluded : Excluded (pack [84] [98] [84, 98, 140, 266] [266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 4 sector0placement0abaabaaaabaa_excluded sector0placement0abaabaaaabab_excluded

private theorem sector0placement0abaabaaaabbaa_excluded : Excluded (pack [84] [98] [161, 273] [266] [140, 161, 266, 273] [84, 98, 161, 273]) :=
  verify_sound (cert := .split 2 4 (.split 4 1 (.split 4 5 (.split 5 1 (.split 5 8 (.split 4 0 (.split 5 0 (.double 5 13 15 10 14 10 12) (.double 8 12 16 17 16 17 12)) (.split 5 0 (.double 5 8 13 12 14 10 14) (.double 5 8 16 12 14 10 12))) (.double 6 13 16 17 16 17 13)) (.double 7 11 15 17 15 17 11)) (.double 6 9 16 17 16 17 9)) (.double 7 8 15 17 15 17 8)) (.split 4 2 (.split 4 4 (.split 5 2 (.split 5 7 (.split 4 0 (.split 5 0 (.double 5 13 16 10 14 10 12) (.double 8 12 15 17 15 17 12)) (.split 5 0 (.double 5 8 13 12 14 10 14) (.double 5 8 15 12 14 10 12))) (.double 6 13 15 17 15 17 13)) (.double 7 11 16 17 16 17 11)) (.double 6 9 15 17 15 17 9)) (.double 7 8 16 17 16 17 8))) (by decide +kernel)

private theorem sector0placement0abaabaaaabbab_excluded : Excluded (pack [84] [98] [161, 273] [266] [140, 161, 266, 273] [140, 266]) :=
  verify_sound (cert := .double 5 12 14 17 14 17 12) (by decide +kernel)

private theorem sector0placement0abaabaaaabba_excluded : Excluded (pack [84] [98] [161, 273] [266] [140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 3 sector0placement0abaabaaaabbaa_excluded sector0placement0abaabaaaabbab_excluded

private theorem sector0placement0abaabaaaabbb_excluded : Excluded (pack [84] [98] [161, 273] [266] [84, 98] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 10 14 17 14 17 10) (by decide +kernel)

private theorem sector0placement0abaabaaaabb_excluded : Excluded (pack [84] [98] [161, 273] [266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 6 sector0placement0abaabaaaabba_excluded sector0placement0abaabaaaabbb_excluded

private theorem sector0placement0abaabaaaab_excluded : Excluded (pack [84] [98] [84, 98, 140, 161, 266, 273] [266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector0placement0abaabaaaaba_excluded sector0placement0abaabaaaabb_excluded

private theorem sector0placement0abaabaaaa_excluded : Excluded (pack [84] [98] [84, 98, 140, 161, 266, 273] [84, 266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 1 sector0placement0abaabaaaaa_excluded sector0placement0abaabaaaab_excluded

private theorem sector0placement0abaabaaab_excluded : Excluded (pack [84] [98] [84, 98, 140, 161, 266, 273] [98] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 6 9 13 17 13 17 9) (by decide +kernel)

private theorem sector0placement0abaabaaa_excluded : Excluded (pack [84] [98] [84, 98, 140, 161, 266, 273] [84, 98, 266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 5 sector0placement0abaabaaaa_excluded sector0placement0abaabaaab_excluded

private theorem sector0placement0abaabaab_excluded : Excluded (pack [84] [98] [84, 98, 140, 161, 266, 273] [273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 7 8 11 17 11 17 8) (by decide +kernel)

private theorem sector0placement0abaabaa_excluded : Excluded (pack [84] [98] [84, 98, 140, 161, 266, 273] [84, 98, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 0 sector0placement0abaabaaa_excluded sector0placement0abaabaab_excluded

private theorem sector0placement0abaababaaaaaa_excluded : Excluded (pack [84] [266] [140] [98] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 1 (.split 5 0 (.split 4 3 (.split 4 8 (.split 5 5 (.split 5 7 (.split 4 0 (.split 5 1 (.double 5 8 11 12 16 10 16) (.double 5 8 14 12 16 10 12)) (.split 5 1 (.double 5 11 15 10 16 10 12) (.double 8 12 14 17 14 17 12))) (.double 7 13 15 17 15 17 13)) (.double 5 12 16 17 16 17 12)) (.double 5 10 16 17 16 17 10)) (.double 6 9 14 17 14 17 9)) (.double 6 11 14 17 14 17 11)) (.double 7 8 15 17 15 17 8)) (by decide +kernel)

private theorem sector0placement0abaababaaaaabaa_excluded : Excluded (pack [84] [266] [98, 266] [98] [84, 98, 266, 273] [98, 140, 161, 266]) :=
  verify_sound (cert := .split 2 3 (.split 4 0 (.split 4 5 (.split 5 2 (.split 5 6 (.split 4 1 (.split 5 0 (.double 5 11 14 10 15 10 12) (.double 8 12 16 17 16 17 12)) (.split 5 0 (.double 5 8 11 12 15 10 15) (.double 5 8 16 12 15 10 12))) (.double 7 13 14 17 14 17 13)) (.double 6 11 16 17 16 17 11)) (.double 6 9 16 17 16 17 9)) (.double 7 8 14 17 14 17 8)) (.split 4 2 (.split 4 3 (.split 5 0 (.split 5 8 (.split 4 0 (.split 5 1 (.double 5 8 14 12 15 10 12) (.double 5 8 11 12 15 10 15)) (.split 5 1 (.double 8 12 14 17 14 17 12) (.double 5 11 16 10 15 10 12))) (.double 7 13 16 17 16 17 13)) (.double 6 11 14 17 14 17 11)) (.double 6 9 14 17 14 17 9)) (.double 7 8 16 17 16 17 8))) (by decide +kernel)

private theorem sector0placement0abaababaaaaabab_excluded : Excluded (pack [84] [266] [98, 266] [98] [84, 98, 266, 273] [84, 273]) :=
  verify_sound (cert := .double 5 12 15 17 15 17 12) (by decide +kernel)

private theorem sector0placement0abaababaaaaaba_excluded : Excluded (pack [84] [266] [98, 266] [98] [84, 98, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 4 sector0placement0abaababaaaaabaa_excluded sector0placement0abaababaaaaabab_excluded

private theorem sector0placement0abaababaaaaabb_excluded : Excluded (pack [84] [266] [98, 266] [98] [140, 161] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 10 15 17 15 17 10) (by decide +kernel)

private theorem sector0placement0abaababaaaaab_excluded : Excluded (pack [84] [266] [98, 266] [98] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 7 sector0placement0abaababaaaaaba_excluded sector0placement0abaababaaaaabb_excluded

private theorem sector0placement0abaababaaaaa_excluded : Excluded (pack [84] [266] [98, 140, 266] [98] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 1 sector0placement0abaababaaaaaa_excluded sector0placement0abaababaaaaab_excluded

private theorem sector0placement0abaababaaaab_excluded : Excluded (pack [84] [266] [84] [98] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 0 (.split 5 1 (.split 4 4 (.split 4 8 (.split 5 5 (.split 5 6 (.split 4 1 (.split 5 0 (.double 5 8 11 12 16 10 16) (.double 5 8 15 12 16 10 12)) (.split 5 0 (.double 5 11 14 10 16 10 12) (.double 8 12 15 17 15 17 12))) (.double 7 13 14 17 14 17 13)) (.double 5 12 16 17 16 17 12)) (.double 5 10 16 17 16 17 10)) (.double 6 9 15 17 15 17 9)) (.double 6 11 15 17 15 17 11)) (.double 7 8 14 17 14 17 8)) (by decide +kernel)

private theorem sector0placement0abaababaaaa_excluded : Excluded (pack [84] [266] [84, 98, 140, 266] [98] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 4 sector0placement0abaababaaaaa_excluded sector0placement0abaababaaaab_excluded

private theorem sector0placement0abaababaaabaa_excluded : Excluded (pack [84] [266] [161, 273] [98] [140, 161, 266, 273] [84, 98, 161, 273]) :=
  verify_sound (cert := .split 2 4 (.split 4 1 (.split 4 5 (.split 5 2 (.split 5 7 (.split 4 0 (.split 5 0 (.double 8 12 16 17 16 17 12) (.double 5 11 15 10 14 10 12)) (.split 5 0 (.double 5 8 16 12 14 10 12) (.double 5 8 11 12 14 10 14))) (.double 7 13 15 17 15 17 13)) (.double 6 11 16 17 16 17 11)) (.double 6 9 16 17 16 17 9)) (.double 7 8 15 17 15 17 8)) (.split 4 2 (.split 4 4 (.split 5 1 (.split 5 8 (.split 4 0 (.split 5 0 (.double 8 12 15 17 15 17 12) (.double 5 11 16 10 14 10 12)) (.split 5 0 (.double 5 8 15 12 14 10 12) (.double 5 8 11 12 14 10 14))) (.double 7 13 16 17 16 17 13)) (.double 6 11 15 17 15 17 11)) (.double 6 9 15 17 15 17 9)) (.double 7 8 16 17 16 17 8))) (by decide +kernel)

private theorem sector0placement0abaababaaabab_excluded : Excluded (pack [84] [266] [161, 273] [98] [140, 161, 266, 273] [140, 266]) :=
  verify_sound (cert := .double 5 12 14 17 14 17 12) (by decide +kernel)

private theorem sector0placement0abaababaaaba_excluded : Excluded (pack [84] [266] [161, 273] [98] [140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 3 sector0placement0abaababaaabaa_excluded sector0placement0abaababaaabab_excluded

private theorem sector0placement0abaababaaabb_excluded : Excluded (pack [84] [266] [161, 273] [98] [84, 98] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 10 14 17 14 17 10) (by decide +kernel)

private theorem sector0placement0abaababaaab_excluded : Excluded (pack [84] [266] [161, 273] [98] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 6 sector0placement0abaababaaaba_excluded sector0placement0abaababaaabb_excluded

private theorem sector0placement0abaababaaa_excluded : Excluded (pack [84] [266] [84, 98, 140, 161, 266, 273] [98] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector0placement0abaababaaaa_excluded sector0placement0abaababaaab_excluded

private theorem sector0placement0abaababaabaaa_excluded : Excluded (pack [84] [266] [140] [273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 1 (.split 5 0 (.split 4 3 (.split 4 8 (.split 5 5 (.split 5 7 (.split 4 0 (.split 5 1 (.double 8 11 16 17 16 17 11) (.double 5 13 14 10 16 10 12)) (.split 5 1 (.double 5 9 15 12 16 10 12) (.double 5 9 13 12 16 10 16))) (.double 7 13 15 17 15 17 13)) (.double 5 12 16 17 16 17 12)) (.double 5 10 16 17 16 17 10)) (.double 6 9 14 17 14 17 9)) (.double 6 11 14 17 14 17 11)) (.double 7 8 15 17 15 17 8)) (by decide +kernel)

private theorem sector0placement0abaababaabaabaa_excluded : Excluded (pack [84] [266] [98, 266] [273] [84, 98, 266, 273] [98, 140, 161, 266]) :=
  verify_sound (cert := .split 2 3 (.split 4 0 (.split 4 5 (.split 5 2 (.split 5 6 (.split 4 1 (.split 5 0 (.double 5 9 14 12 15 10 12) (.double 5 9 13 12 15 10 15)) (.split 5 0 (.double 8 11 15 17 15 17 11) (.double 5 13 16 10 15 10 12))) (.double 7 13 14 17 14 17 13)) (.double 6 11 16 17 16 17 11)) (.double 6 9 16 17 16 17 9)) (.double 7 8 14 17 14 17 8)) (.split 4 2 (.split 4 3 (.split 5 0 (.split 5 8 (.split 4 0 (.split 5 1 (.double 5 13 14 10 15 10 12) (.double 8 11 15 17 15 17 11)) (.split 5 1 (.double 5 9 13 12 15 10 15) (.double 5 9 16 12 15 10 12))) (.double 7 13 16 17 16 17 13)) (.double 6 11 14 17 14 17 11)) (.double 6 9 14 17 14 17 9)) (.double 7 8 16 17 16 17 8))) (by decide +kernel)

private theorem sector0placement0abaababaabaabab_excluded : Excluded (pack [84] [266] [98, 266] [273] [84, 98, 266, 273] [84, 273]) :=
  verify_sound (cert := .double 5 12 15 17 15 17 12) (by decide +kernel)

private theorem sector0placement0abaababaabaaba_excluded : Excluded (pack [84] [266] [98, 266] [273] [84, 98, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 4 sector0placement0abaababaabaabaa_excluded sector0placement0abaababaabaabab_excluded

private theorem sector0placement0abaababaabaabb_excluded : Excluded (pack [84] [266] [98, 266] [273] [140, 161] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 10 15 17 15 17 10) (by decide +kernel)

private theorem sector0placement0abaababaabaab_excluded : Excluded (pack [84] [266] [98, 266] [273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 7 sector0placement0abaababaabaaba_excluded sector0placement0abaababaabaabb_excluded

private theorem sector0placement0abaababaabaa_excluded : Excluded (pack [84] [266] [98, 140, 266] [273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 1 sector0placement0abaababaabaaa_excluded sector0placement0abaababaabaab_excluded

private theorem sector0placement0abaababaabab_excluded : Excluded (pack [84] [266] [84] [273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 0 (.split 5 1 (.split 4 4 (.split 4 8 (.split 5 5 (.split 5 6 (.split 4 1 (.split 5 0 (.double 8 11 16 17 16 17 11) (.double 5 13 15 10 16 10 12)) (.split 5 0 (.double 5 9 14 12 16 10 12) (.double 5 9 13 12 16 10 16))) (.double 7 13 14 17 14 17 13)) (.double 5 12 16 17 16 17 12)) (.double 5 10 16 17 16 17 10)) (.double 6 9 15 17 15 17 9)) (.double 6 11 15 17 15 17 11)) (.double 7 8 14 17 14 17 8)) (by decide +kernel)

private theorem sector0placement0abaababaaba_excluded : Excluded (pack [84] [266] [84, 98, 140, 266] [273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 4 sector0placement0abaababaabaa_excluded sector0placement0abaababaabab_excluded

private theorem sector0placement0abaababaabbaa_excluded : Excluded (pack [84] [266] [161, 273] [273] [140, 161, 266, 273] [84, 98, 161, 273]) :=
  verify_sound (cert := .split 2 4 (.split 4 1 (.split 4 5 (.split 5 2 (.split 5 7 (.split 4 0 (.split 5 0 (.double 5 9 13 12 14 10 14) (.double 5 9 15 12 14 10 12)) (.split 5 0 (.double 5 13 16 10 14 10 12) (.double 8 11 14 17 14 17 11))) (.double 7 13 15 17 15 17 13)) (.double 6 11 16 17 16 17 11)) (.double 6 9 16 17 16 17 9)) (.double 7 8 15 17 15 17 8)) (.split 4 2 (.split 4 4 (.split 5 1 (.split 5 8 (.split 4 0 (.split 5 0 (.double 5 9 13 12 14 10 14) (.double 5 9 16 12 14 10 12)) (.split 5 0 (.double 5 13 15 10 14 10 12) (.double 8 11 14 17 14 17 11))) (.double 7 13 16 17 16 17 13)) (.double 6 11 15 17 15 17 11)) (.double 6 9 15 17 15 17 9)) (.double 7 8 16 17 16 17 8))) (by decide +kernel)


end DegreeFour
