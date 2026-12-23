/- GID: D5/S3/Combinatorics/Graph/Distances/RadialMoore/DegreeFour/EmptySector4
   generality: I
   mirror-B: none(waiver:covered-by-degree-four-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Distances/RadialMoore/DegreeFourRefutation.result; instance=D5/S3/Combinatorics/Graph/Distances/RadialMoore/DegreeFour/Boundary.every_sector_excluded
   digest: Check short-walk exclusion certificates for the listed block choices. -/

module

import all D5.S3.Combinatorics.Graph.Distances.RadialMoore.DegreeFour.EmptySector3

namespace DegreeFour
set_option maxHeartbeats 0
set_option maxRecDepth 10000

set_option cbv.maxSteps 400000
private theorem sector0placement0abaababaabbab_excluded : Excluded (pack [84] [266] [161, 273] [273] [140, 161, 266, 273] [140, 266]) :=
  verify_sound (cert := .double 5 12 14 17 14 17 12) (by decide +kernel)

private theorem sector0placement0abaababaabba_excluded : Excluded (pack [84] [266] [161, 273] [273] [140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 3 sector0placement0abaababaabbaa_excluded sector0placement0abaababaabbab_excluded

private theorem sector0placement0abaababaabbb_excluded : Excluded (pack [84] [266] [161, 273] [273] [84, 98] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 10 14 17 14 17 10) (by decide +kernel)

private theorem sector0placement0abaababaabb_excluded : Excluded (pack [84] [266] [161, 273] [273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 6 sector0placement0abaababaabba_excluded sector0placement0abaababaabbb_excluded

private theorem sector0placement0abaababaab_excluded : Excluded (pack [84] [266] [84, 98, 140, 161, 266, 273] [273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector0placement0abaababaaba_excluded sector0placement0abaababaabb_excluded

private theorem sector0placement0abaababaa_excluded : Excluded (pack [84] [266] [84, 98, 140, 161, 266, 273] [98, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 0 sector0placement0abaababaaa_excluded sector0placement0abaababaab_excluded

private theorem sector0placement0abaababab_excluded : Excluded (pack [84] [266] [84, 98, 140, 161, 266, 273] [266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 6 9 11 17 11 17 9) (by decide +kernel)

private theorem sector0placement0abaababa_excluded : Excluded (pack [84] [266] [84, 98, 140, 161, 266, 273] [98, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 3 sector0placement0abaababaa_excluded sector0placement0abaababab_excluded

private theorem sector0placement0abaababb_excluded : Excluded (pack [84] [266] [84, 98, 140, 161, 266, 273] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 7 8 13 17 13 17 8) (by decide +kernel)

private theorem sector0placement0abaabab_excluded : Excluded (pack [84] [266] [84, 98, 140, 161, 266, 273] [84, 98, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 2 sector0placement0abaababa_excluded sector0placement0abaababb_excluded

private theorem sector0placement0abaaba_excluded : Excluded (pack [84] [98, 266] [84, 98, 140, 161, 266, 273] [84, 98, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 1 3 sector0placement0abaabaa_excluded sector0placement0abaabab_excluded

private theorem sector0placement0abaabb_excluded : Excluded (pack [84] [98, 266] [84, 98, 140, 161, 266, 273] [140, 161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 10 12 17 12 17 10) (by decide +kernel)

private theorem sector0placement0abaab_excluded : Excluded (pack [84] [98, 266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 7 sector0placement0abaaba_excluded sector0placement0abaabb_excluded

private theorem sector0placement0abaa_excluded : Excluded (pack [84] [98, 140, 266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 1 1 sector0placement0abaaa_excluded sector0placement0abaab_excluded

private theorem sector0placement0ababaaaaaaa_excluded : Excluded (pack [84] [84] [140] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 1 (.split 5 1 (.split 4 3 (.split 4 8 (.split 5 3 (.split 5 8 (.split 4 0 (.split 5 0 (.double 5 8 14 13 16 10 13) (.double 5 8 12 13 16 10 16)) (.split 5 0 (.double 8 13 14 17 14 17 13) (.double 5 12 15 10 16 10 13))) (.double 5 13 16 17 16 17 13)) (.double 6 12 14 17 14 17 12)) (.double 5 10 16 17 16 17 10)) (.double 6 9 14 17 14 17 9)) (.double 7 11 15 17 15 17 11)) (.double 7 8 15 17 15 17 8)) (by decide +kernel)

private theorem sector0placement0ababaaaaaabaa_excluded : Excluded (pack [84] [84] [98, 266] [140] [84, 98, 266, 273] [84, 98, 266, 273]) :=
  verify_sound (cert := .split 2 3 (.split 4 0 (.split 4 5 (.split 5 0 (.split 5 5 (.split 4 1 (.split 5 1 (.double 5 12 14 10 15 10 13) (.double 8 13 16 17 16 17 13)) (.split 5 1 (.double 5 8 12 13 15 10 15) (.double 5 8 16 13 15 10 13))) (.double 6 12 16 17 16 17 12)) (.double 7 11 14 17 14 17 11)) (.double 6 9 16 17 16 17 9)) (.double 7 8 14 17 14 17 8)) (.split 4 2 (.split 4 3 (.split 5 2 (.split 5 3 (.split 4 0 (.split 5 0 (.double 5 8 14 13 15 10 13) (.double 5 8 12 13 15 10 15)) (.split 5 0 (.double 8 13 14 17 14 17 13) (.double 5 12 16 10 15 10 13))) (.double 6 12 14 17 14 17 12)) (.double 7 11 16 17 16 17 11)) (.double 6 9 14 17 14 17 9)) (.double 7 8 16 17 16 17 8))) (by decide +kernel)

private theorem sector0placement0ababaaaaaabab_excluded : Excluded (pack [84] [84] [98, 266] [140] [84, 98, 266, 273] [140, 161]) :=
  verify_sound (cert := .double 5 13 15 17 15 17 13) (by decide +kernel)

private theorem sector0placement0ababaaaaaaba_excluded : Excluded (pack [84] [84] [98, 266] [140] [84, 98, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 7 sector0placement0ababaaaaaabaa_excluded sector0placement0ababaaaaaabab_excluded

private theorem sector0placement0ababaaaaaabb_excluded : Excluded (pack [84] [84] [98, 266] [140] [140, 161] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 10 15 17 15 17 10) (by decide +kernel)

private theorem sector0placement0ababaaaaaab_excluded : Excluded (pack [84] [84] [98, 266] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 7 sector0placement0ababaaaaaaba_excluded sector0placement0ababaaaaaabb_excluded

private theorem sector0placement0ababaaaaaa_excluded : Excluded (pack [84] [84] [98, 140, 266] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 1 sector0placement0ababaaaaaaa_excluded sector0placement0ababaaaaaab_excluded

private theorem sector0placement0ababaaaaab_excluded : Excluded (pack [84] [84] [84] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 0 (.split 5 0 (.split 4 4 (.split 4 8 (.split 5 4 (.split 5 8 (.split 4 1 (.split 5 1 (.double 5 8 15 13 16 10 13) (.double 5 8 12 13 16 10 16)) (.split 5 1 (.double 8 13 15 17 15 17 13) (.double 5 12 14 10 16 10 13))) (.double 5 13 16 17 16 17 13)) (.double 6 12 15 17 15 17 12)) (.double 5 10 16 17 16 17 10)) (.double 6 9 15 17 15 17 9)) (.double 7 11 14 17 14 17 11)) (.double 7 8 14 17 14 17 8)) (by decide +kernel)

private theorem sector0placement0ababaaaaa_excluded : Excluded (pack [84] [84] [84, 98, 140, 266] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 4 sector0placement0ababaaaaaa_excluded sector0placement0ababaaaaab_excluded

private theorem sector0placement0ababaaaabaa_excluded : Excluded (pack [84] [84] [161, 273] [140] [140, 161, 266, 273] [140, 161, 266, 273]) :=
  verify_sound (cert := .split 2 4 (.split 4 1 (.split 4 5 (.split 5 1 (.split 5 5 (.split 4 0 (.split 5 0 (.double 5 12 15 10 14 10 13) (.double 8 13 16 17 16 17 13)) (.split 5 0 (.double 5 8 12 13 14 10 14) (.double 5 8 16 13 14 10 13))) (.double 6 12 16 17 16 17 12)) (.double 7 11 15 17 15 17 11)) (.double 6 9 16 17 16 17 9)) (.double 7 8 15 17 15 17 8)) (.split 4 2 (.split 4 4 (.split 5 2 (.split 5 4 (.split 4 0 (.split 5 0 (.double 5 12 16 10 14 10 13) (.double 8 13 15 17 15 17 13)) (.split 5 0 (.double 5 8 12 13 14 10 14) (.double 5 8 15 13 14 10 13))) (.double 6 12 15 17 15 17 12)) (.double 7 11 16 17 16 17 11)) (.double 6 9 15 17 15 17 9)) (.double 7 8 16 17 16 17 8))) (by decide +kernel)

private theorem sector0placement0ababaaaabab_excluded : Excluded (pack [84] [84] [161, 273] [140] [140, 161, 266, 273] [84, 98]) :=
  verify_sound (cert := .double 5 13 14 17 14 17 13) (by decide +kernel)

private theorem sector0placement0ababaaaaba_excluded : Excluded (pack [84] [84] [161, 273] [140] [140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 6 sector0placement0ababaaaabaa_excluded sector0placement0ababaaaabab_excluded

private theorem sector0placement0ababaaaabb_excluded : Excluded (pack [84] [84] [161, 273] [140] [84, 98] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 10 14 17 14 17 10) (by decide +kernel)

private theorem sector0placement0ababaaaab_excluded : Excluded (pack [84] [84] [161, 273] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 6 sector0placement0ababaaaaba_excluded sector0placement0ababaaaabb_excluded

private theorem sector0placement0ababaaaa_excluded : Excluded (pack [84] [84] [84, 98, 140, 161, 266, 273] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector0placement0ababaaaaa_excluded sector0placement0ababaaaab_excluded

private theorem sector0placement0ababaaabaaa_excluded : Excluded (pack [84] [84] [140] [98] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 1 (.split 5 1 (.split 4 3 (.split 4 8 (.split 5 3 (.split 5 8 (.split 4 0 (.split 5 0 (.double 5 11 14 10 16 10 13) (.double 8 12 16 17 16 17 12)) (.split 5 0 (.double 5 9 11 13 16 10 16) (.double 5 9 15 13 16 10 13))) (.double 5 13 16 17 16 17 13)) (.double 6 12 14 17 14 17 12)) (.double 5 10 16 17 16 17 10)) (.double 6 9 14 17 14 17 9)) (.double 7 11 15 17 15 17 11)) (.double 7 8 15 17 15 17 8)) (by decide +kernel)

private theorem sector0placement0ababaaabaabaa_excluded : Excluded (pack [84] [84] [98, 266] [98] [84, 98, 266, 273] [84, 98, 266, 273]) :=
  verify_sound (cert := .split 2 3 (.split 4 0 (.split 4 5 (.split 5 0 (.split 5 5 (.split 4 1 (.split 5 1 (.double 5 9 14 13 15 10 13) (.double 5 9 11 13 15 10 15)) (.split 5 1 (.double 8 12 15 17 15 17 12) (.double 5 11 16 10 15 10 13))) (.double 6 12 16 17 16 17 12)) (.double 7 11 14 17 14 17 11)) (.double 6 9 16 17 16 17 9)) (.double 7 8 14 17 14 17 8)) (.split 4 2 (.split 4 3 (.split 5 2 (.split 5 3 (.split 4 0 (.split 5 0 (.double 5 11 14 10 15 10 13) (.double 8 12 15 17 15 17 12)) (.split 5 0 (.double 5 9 11 13 15 10 15) (.double 5 9 16 13 15 10 13))) (.double 6 12 14 17 14 17 12)) (.double 7 11 16 17 16 17 11)) (.double 6 9 14 17 14 17 9)) (.double 7 8 16 17 16 17 8))) (by decide +kernel)

private theorem sector0placement0ababaaabaabab_excluded : Excluded (pack [84] [84] [98, 266] [98] [84, 98, 266, 273] [140, 161]) :=
  verify_sound (cert := .double 5 13 15 17 15 17 13) (by decide +kernel)

private theorem sector0placement0ababaaabaaba_excluded : Excluded (pack [84] [84] [98, 266] [98] [84, 98, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 7 sector0placement0ababaaabaabaa_excluded sector0placement0ababaaabaabab_excluded

private theorem sector0placement0ababaaabaabb_excluded : Excluded (pack [84] [84] [98, 266] [98] [140, 161] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 10 15 17 15 17 10) (by decide +kernel)

private theorem sector0placement0ababaaabaab_excluded : Excluded (pack [84] [84] [98, 266] [98] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 7 sector0placement0ababaaabaaba_excluded sector0placement0ababaaabaabb_excluded

private theorem sector0placement0ababaaabaa_excluded : Excluded (pack [84] [84] [98, 140, 266] [98] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 1 sector0placement0ababaaabaaa_excluded sector0placement0ababaaabaab_excluded

private theorem sector0placement0ababaaabab_excluded : Excluded (pack [84] [84] [84] [98] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 0 (.split 5 0 (.split 4 4 (.split 4 8 (.split 5 4 (.split 5 8 (.split 4 1 (.split 5 1 (.double 5 11 15 10 16 10 13) (.double 8 12 16 17 16 17 12)) (.split 5 1 (.double 5 9 11 13 16 10 16) (.double 5 9 14 13 16 10 13))) (.double 5 13 16 17 16 17 13)) (.double 6 12 15 17 15 17 12)) (.double 5 10 16 17 16 17 10)) (.double 6 9 15 17 15 17 9)) (.double 7 11 14 17 14 17 11)) (.double 7 8 14 17 14 17 8)) (by decide +kernel)

private theorem sector0placement0ababaaaba_excluded : Excluded (pack [84] [84] [84, 98, 140, 266] [98] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 4 sector0placement0ababaaabaa_excluded sector0placement0ababaaabab_excluded

private theorem sector0placement0ababaaabbaa_excluded : Excluded (pack [84] [84] [161, 273] [98] [140, 161, 266, 273] [140, 161, 266, 273]) :=
  verify_sound (cert := .split 2 4 (.split 4 1 (.split 4 5 (.split 5 1 (.split 5 5 (.split 4 0 (.split 5 0 (.double 5 9 15 13 14 10 13) (.double 5 9 11 13 14 10 14)) (.split 5 0 (.double 8 12 14 17 14 17 12) (.double 5 11 16 10 14 10 13))) (.double 6 12 16 17 16 17 12)) (.double 7 11 15 17 15 17 11)) (.double 6 9 16 17 16 17 9)) (.double 7 8 15 17 15 17 8)) (.split 4 2 (.split 4 4 (.split 5 2 (.split 5 4 (.split 4 0 (.split 5 0 (.double 5 9 16 13 14 10 13) (.double 5 9 11 13 14 10 14)) (.split 5 0 (.double 8 12 14 17 14 17 12) (.double 5 11 15 10 14 10 13))) (.double 6 12 15 17 15 17 12)) (.double 7 11 16 17 16 17 11)) (.double 6 9 15 17 15 17 9)) (.double 7 8 16 17 16 17 8))) (by decide +kernel)

private theorem sector0placement0ababaaabbab_excluded : Excluded (pack [84] [84] [161, 273] [98] [140, 161, 266, 273] [84, 98]) :=
  verify_sound (cert := .double 5 13 14 17 14 17 13) (by decide +kernel)

private theorem sector0placement0ababaaabba_excluded : Excluded (pack [84] [84] [161, 273] [98] [140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 6 sector0placement0ababaaabbaa_excluded sector0placement0ababaaabbab_excluded

private theorem sector0placement0ababaaabbb_excluded : Excluded (pack [84] [84] [161, 273] [98] [84, 98] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 10 14 17 14 17 10) (by decide +kernel)

private theorem sector0placement0ababaaabb_excluded : Excluded (pack [84] [84] [161, 273] [98] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 6 sector0placement0ababaaabba_excluded sector0placement0ababaaabbb_excluded

private theorem sector0placement0ababaaab_excluded : Excluded (pack [84] [84] [84, 98, 140, 161, 266, 273] [98] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector0placement0ababaaaba_excluded sector0placement0ababaaabb_excluded

private theorem sector0placement0ababaaa_excluded : Excluded (pack [84] [84] [84, 98, 140, 161, 266, 273] [98, 140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 1 sector0placement0ababaaaa_excluded sector0placement0ababaaab_excluded

private theorem sector0placement0ababaab_excluded : Excluded (pack [84] [84] [84, 98, 140, 161, 266, 273] [266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 10 13 17 13 17 10) (by decide +kernel)

private theorem sector0placement0ababaa_excluded : Excluded (pack [84] [84] [84, 98, 140, 161, 266, 273] [98, 140, 266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 8 sector0placement0ababaaa_excluded sector0placement0ababaab_excluded

private theorem sector0placement0ababab_excluded : Excluded (pack [84] [84] [84, 98, 140, 161, 266, 273] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 6 9 12 17 12 17 9) (by decide +kernel)

private theorem sector0placement0ababa_excluded : Excluded (pack [84] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 4 sector0placement0ababaa_excluded sector0placement0ababab_excluded

private theorem sector0placement0ababb_excluded : Excluded (pack [84] [84] [84, 98, 140, 161, 266, 273] [161, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 7 8 11 17 11 17 8) (by decide +kernel)

private theorem sector0placement0abab_excluded : Excluded (pack [84] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 0 sector0placement0ababa_excluded sector0placement0ababb_excluded

private theorem sector0placement0aba_excluded : Excluded (pack [84] [84, 98, 140, 266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 1 4 sector0placement0abaa_excluded sector0placement0abab_excluded

private theorem sector0placement0abbaaaaaaaa_excluded : Excluded (pack [84] [161] [140] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 1 (.split 5 2 (.split 4 3 (.split 4 8 (.split 5 4 (.split 5 6 (.split 4 0 (.split 5 0 (.double 8 13 16 17 16 17 13) (.double 5 12 14 10 16 10 11)) (.split 5 0 (.double 5 9 15 11 16 10 11) (.double 5 9 12 11 16 10 16))) (.double 6 13 14 17 14 17 13)) (.double 7 12 15 17 15 17 12)) (.double 5 10 16 17 16 17 10)) (.double 6 9 14 17 14 17 9)) (.double 5 11 16 17 16 17 11)) (.double 7 8 15 17 15 17 8)) (by decide +kernel)

private theorem sector0placement0abbaaaaaaabaa_excluded : Excluded (pack [84] [161] [98, 266] [140] [84, 98, 266, 273] [84, 140, 161, 273]) :=
  verify_sound (cert := .split 2 3 (.split 4 0 (.split 4 5 (.split 5 3 (.split 5 8 (.split 4 1 (.split 5 0 (.double 5 9 12 11 15 10 15) (.double 5 9 14 11 15 10 11)) (.split 5 0 (.double 5 12 16 10 15 10 11) (.double 8 13 15 17 15 17 13))) (.double 6 13 16 17 16 17 13)) (.double 7 12 14 17 14 17 12)) (.double 6 9 16 17 16 17 9)) (.double 7 8 14 17 14 17 8)) (.split 4 2 (.split 4 3 (.split 5 5 (.split 5 6 (.split 4 0 (.split 5 0 (.double 8 13 15 17 15 17 13) (.double 5 12 14 10 15 10 11)) (.split 5 0 (.double 5 9 16 11 15 10 11) (.double 5 9 12 11 15 10 15))) (.double 6 13 14 17 14 17 13)) (.double 7 12 16 17 16 17 12)) (.double 6 9 14 17 14 17 9)) (.double 7 8 16 17 16 17 8))) (by decide +kernel)

private theorem sector0placement0abbaaaaaaabab_excluded : Excluded (pack [84] [161] [98, 266] [140] [84, 98, 266, 273] [98, 266]) :=
  verify_sound (cert := .double 5 11 15 17 15 17 11) (by decide +kernel)

private theorem sector0placement0abbaaaaaaaba_excluded : Excluded (pack [84] [161] [98, 266] [140] [84, 98, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 1 sector0placement0abbaaaaaaabaa_excluded sector0placement0abbaaaaaaabab_excluded

private theorem sector0placement0abbaaaaaaabb_excluded : Excluded (pack [84] [161] [98, 266] [140] [140, 161] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 10 15 17 15 17 10) (by decide +kernel)

private theorem sector0placement0abbaaaaaaab_excluded : Excluded (pack [84] [161] [98, 266] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 7 sector0placement0abbaaaaaaaba_excluded sector0placement0abbaaaaaaabb_excluded

private theorem sector0placement0abbaaaaaaa_excluded : Excluded (pack [84] [161] [98, 140, 266] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 1 sector0placement0abbaaaaaaaa_excluded sector0placement0abbaaaaaaab_excluded

private theorem sector0placement0abbaaaaaab_excluded : Excluded (pack [84] [161] [84] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 0 (.split 5 2 (.split 4 4 (.split 4 8 (.split 5 3 (.split 5 7 (.split 4 1 (.split 5 0 (.double 5 12 15 10 16 10 11) (.double 8 13 16 17 16 17 13)) (.split 5 0 (.double 5 9 12 11 16 10 16) (.double 5 9 14 11 16 10 11))) (.double 6 13 15 17 15 17 13)) (.double 7 12 14 17 14 17 12)) (.double 5 10 16 17 16 17 10)) (.double 6 9 15 17 15 17 9)) (.double 5 11 16 17 16 17 11)) (.double 7 8 14 17 14 17 8)) (by decide +kernel)

private theorem sector0placement0abbaaaaaa_excluded : Excluded (pack [84] [161] [84, 98, 140, 266] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 4 sector0placement0abbaaaaaaa_excluded sector0placement0abbaaaaaab_excluded

private theorem sector0placement0abbaaaaabaa_excluded : Excluded (pack [84] [161] [161, 273] [140] [140, 161, 266, 273] [84, 98, 140, 266]) :=
  verify_sound (cert := .split 2 4 (.split 4 1 (.split 4 5 (.split 5 4 (.split 5 8 (.split 4 0 (.split 5 1 (.double 5 9 12 11 14 10 14) (.double 5 9 15 11 14 10 11)) (.split 5 1 (.double 5 12 16 10 14 10 11) (.double 8 13 14 17 14 17 13))) (.double 6 13 16 17 16 17 13)) (.double 7 12 15 17 15 17 12)) (.double 6 9 16 17 16 17 9)) (.double 7 8 15 17 15 17 8)) (.split 4 2 (.split 4 4 (.split 5 5 (.split 5 7 (.split 4 0 (.split 5 1 (.double 5 9 16 11 14 10 11) (.double 5 9 12 11 14 10 14)) (.split 5 1 (.double 8 13 14 17 14 17 13) (.double 5 12 15 10 14 10 11))) (.double 6 13 15 17 15 17 13)) (.double 7 12 16 17 16 17 12)) (.double 6 9 15 17 15 17 9)) (.double 7 8 16 17 16 17 8))) (by decide +kernel)

private theorem sector0placement0abbaaaaabab_excluded : Excluded (pack [84] [161] [161, 273] [140] [140, 161, 266, 273] [161, 273]) :=
  verify_sound (cert := .double 5 11 14 17 14 17 11) (by decide +kernel)

private theorem sector0placement0abbaaaaaba_excluded : Excluded (pack [84] [161] [161, 273] [140] [140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 0 sector0placement0abbaaaaabaa_excluded sector0placement0abbaaaaabab_excluded

private theorem sector0placement0abbaaaaabb_excluded : Excluded (pack [84] [161] [161, 273] [140] [84, 98] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 10 14 17 14 17 10) (by decide +kernel)

private theorem sector0placement0abbaaaaab_excluded : Excluded (pack [84] [161] [161, 273] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 6 sector0placement0abbaaaaaba_excluded sector0placement0abbaaaaabb_excluded

private theorem sector0placement0abbaaaaa_excluded : Excluded (pack [84] [161] [84, 98, 140, 161, 266, 273] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector0placement0abbaaaaaa_excluded sector0placement0abbaaaaab_excluded

private theorem sector0placement0abbaaaabaaa_excluded : Excluded (pack [84] [161] [140] [273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 1 (.split 5 2 (.split 4 3 (.split 4 8 (.split 5 4 (.split 5 6 (.split 4 0 (.split 5 0 (.double 5 8 13 11 16 10 16) (.double 5 8 14 11 16 10 11)) (.split 5 0 (.double 5 13 15 10 16 10 11) (.double 8 11 14 17 14 17 11))) (.double 6 13 14 17 14 17 13)) (.double 7 12 15 17 15 17 12)) (.double 5 10 16 17 16 17 10)) (.double 6 9 14 17 14 17 9)) (.double 5 11 16 17 16 17 11)) (.double 7 8 15 17 15 17 8)) (by decide +kernel)

private theorem sector0placement0abbaaaabaabaa_excluded : Excluded (pack [84] [161] [98, 266] [273] [84, 98, 266, 273] [84, 140, 161, 273]) :=
  verify_sound (cert := .split 2 3 (.split 4 0 (.split 4 5 (.split 5 3 (.split 5 8 (.split 4 1 (.split 5 0 (.double 8 11 16 17 16 17 11) (.double 5 13 14 10 15 10 11)) (.split 5 0 (.double 5 8 16 11 15 10 11) (.double 5 8 13 11 15 10 15))) (.double 6 13 16 17 16 17 13)) (.double 7 12 14 17 14 17 12)) (.double 6 9 16 17 16 17 9)) (.double 7 8 14 17 14 17 8)) (.split 4 2 (.split 4 3 (.split 5 5 (.split 5 6 (.split 4 0 (.split 5 0 (.double 5 8 13 11 15 10 15) (.double 5 8 14 11 15 10 11)) (.split 5 0 (.double 5 13 16 10 15 10 11) (.double 8 11 14 17 14 17 11))) (.double 6 13 14 17 14 17 13)) (.double 7 12 16 17 16 17 12)) (.double 6 9 14 17 14 17 9)) (.double 7 8 16 17 16 17 8))) (by decide +kernel)

private theorem sector0placement0abbaaaabaabab_excluded : Excluded (pack [84] [161] [98, 266] [273] [84, 98, 266, 273] [98, 266]) :=
  verify_sound (cert := .double 5 11 15 17 15 17 11) (by decide +kernel)

private theorem sector0placement0abbaaaabaaba_excluded : Excluded (pack [84] [161] [98, 266] [273] [84, 98, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 1 sector0placement0abbaaaabaabaa_excluded sector0placement0abbaaaabaabab_excluded

private theorem sector0placement0abbaaaabaabb_excluded : Excluded (pack [84] [161] [98, 266] [273] [140, 161] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 10 15 17 15 17 10) (by decide +kernel)

private theorem sector0placement0abbaaaabaab_excluded : Excluded (pack [84] [161] [98, 266] [273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 7 sector0placement0abbaaaabaaba_excluded sector0placement0abbaaaabaabb_excluded

private theorem sector0placement0abbaaaabaa_excluded : Excluded (pack [84] [161] [98, 140, 266] [273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 1 sector0placement0abbaaaabaaa_excluded sector0placement0abbaaaabaab_excluded

private theorem sector0placement0abbaaaabab_excluded : Excluded (pack [84] [161] [84] [273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 0 (.split 5 2 (.split 4 4 (.split 4 8 (.split 5 3 (.split 5 7 (.split 4 1 (.split 5 0 (.double 5 8 15 11 16 10 11) (.double 5 8 13 11 16 10 16)) (.split 5 0 (.double 8 11 15 17 15 17 11) (.double 5 13 14 10 16 10 11))) (.double 6 13 15 17 15 17 13)) (.double 7 12 14 17 14 17 12)) (.double 5 10 16 17 16 17 10)) (.double 6 9 15 17 15 17 9)) (.double 5 11 16 17 16 17 11)) (.double 7 8 14 17 14 17 8)) (by decide +kernel)

private theorem sector0placement0abbaaaaba_excluded : Excluded (pack [84] [161] [84, 98, 140, 266] [273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 4 sector0placement0abbaaaabaa_excluded sector0placement0abbaaaabab_excluded

private theorem sector0placement0abbaaaabbaa_excluded : Excluded (pack [84] [161] [161, 273] [273] [140, 161, 266, 273] [84, 98, 140, 266]) :=
  verify_sound (cert := .split 2 4 (.split 4 1 (.split 4 5 (.split 5 4 (.split 5 8 (.split 4 0 (.split 5 1 (.double 8 11 16 17 16 17 11) (.double 5 13 15 10 14 10 11)) (.split 5 1 (.double 5 8 16 11 14 10 11) (.double 5 8 13 11 14 10 14))) (.double 6 13 16 17 16 17 13)) (.double 7 12 15 17 15 17 12)) (.double 6 9 16 17 16 17 9)) (.double 7 8 15 17 15 17 8)) (.split 4 2 (.split 4 4 (.split 5 5 (.split 5 7 (.split 4 0 (.split 5 1 (.double 5 13 16 10 14 10 11) (.double 8 11 15 17 15 17 11)) (.split 5 1 (.double 5 8 13 11 14 10 14) (.double 5 8 15 11 14 10 11))) (.double 6 13 15 17 15 17 13)) (.double 7 12 16 17 16 17 12)) (.double 6 9 15 17 15 17 9)) (.double 7 8 16 17 16 17 8))) (by decide +kernel)

private theorem sector0placement0abbaaaabbab_excluded : Excluded (pack [84] [161] [161, 273] [273] [140, 161, 266, 273] [161, 273]) :=
  verify_sound (cert := .double 5 11 14 17 14 17 11) (by decide +kernel)

private theorem sector0placement0abbaaaabba_excluded : Excluded (pack [84] [161] [161, 273] [273] [140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 0 sector0placement0abbaaaabbaa_excluded sector0placement0abbaaaabbab_excluded

private theorem sector0placement0abbaaaabbb_excluded : Excluded (pack [84] [161] [161, 273] [273] [84, 98] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 10 14 17 14 17 10) (by decide +kernel)

private theorem sector0placement0abbaaaabb_excluded : Excluded (pack [84] [161] [161, 273] [273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 6 sector0placement0abbaaaabba_excluded sector0placement0abbaaaabbb_excluded

private theorem sector0placement0abbaaaab_excluded : Excluded (pack [84] [161] [84, 98, 140, 161, 266, 273] [273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector0placement0abbaaaaba_excluded sector0placement0abbaaaabb_excluded

private theorem sector0placement0abbaaaa_excluded : Excluded (pack [84] [161] [84, 98, 140, 161, 266, 273] [140, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 0 sector0placement0abbaaaaa_excluded sector0placement0abbaaaab_excluded

private theorem sector0placement0abbaaab_excluded : Excluded (pack [84] [161] [84, 98, 140, 161, 266, 273] [161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 6 9 13 17 13 17 9) (by decide +kernel)

private theorem sector0placement0abbaaa_excluded : Excluded (pack [84] [161] [84, 98, 140, 161, 266, 273] [140, 161, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 5 sector0placement0abbaaaa_excluded sector0placement0abbaaab_excluded

private theorem sector0placement0abbaab_excluded : Excluded (pack [84] [161] [84, 98, 140, 161, 266, 273] [266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 7 8 12 17 12 17 8) (by decide +kernel)

private theorem sector0placement0abbaa_excluded : Excluded (pack [84] [161] [84, 98, 140, 161, 266, 273] [140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 1 sector0placement0abbaaa_excluded sector0placement0abbaab_excluded

private theorem sector0placement0abbabaaaaaa_excluded : Excluded (pack [84] [273] [140] [266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 1 (.split 5 2 (.split 4 3 (.split 4 8 (.split 5 3 (.split 5 7 (.split 4 0 (.split 5 0 (.double 8 12 16 17 16 17 12) (.double 5 13 14 10 16 10 11)) (.split 5 0 (.double 5 9 15 11 16 10 11) (.double 5 9 13 11 16 10 16))) (.double 7 13 15 17 15 17 13)) (.double 6 12 14 17 14 17 12)) (.double 5 10 16 17 16 17 10)) (.double 6 9 14 17 14 17 9)) (.double 5 11 16 17 16 17 11)) (.double 7 8 15 17 15 17 8)) (by decide +kernel)

private theorem sector0placement0abbabaaaaabaa_excluded : Excluded (pack [84] [273] [98, 266] [266] [84, 98, 266, 273] [84, 140, 161, 273]) :=
  verify_sound (cert := .split 2 3 (.split 4 0 (.split 4 5 (.split 5 5 (.split 5 6 (.split 4 1 (.split 5 0 (.double 5 9 13 11 15 10 15) (.double 5 9 14 11 15 10 11)) (.split 5 0 (.double 5 13 16 10 15 10 11) (.double 8 12 15 17 15 17 12))) (.double 7 13 14 17 14 17 13)) (.double 6 12 16 17 16 17 12)) (.double 6 9 16 17 16 17 9)) (.double 7 8 14 17 14 17 8)) (.split 4 2 (.split 4 3 (.split 5 3 (.split 5 8 (.split 4 0 (.split 5 0 (.double 8 12 15 17 15 17 12) (.double 5 13 14 10 15 10 11)) (.split 5 0 (.double 5 9 16 11 15 10 11) (.double 5 9 13 11 15 10 15))) (.double 7 13 16 17 16 17 13)) (.double 6 12 14 17 14 17 12)) (.double 6 9 14 17 14 17 9)) (.double 7 8 16 17 16 17 8))) (by decide +kernel)

private theorem sector0placement0abbabaaaaabab_excluded : Excluded (pack [84] [273] [98, 266] [266] [84, 98, 266, 273] [98, 266]) :=
  verify_sound (cert := .double 5 11 15 17 15 17 11) (by decide +kernel)

private theorem sector0placement0abbabaaaaaba_excluded : Excluded (pack [84] [273] [98, 266] [266] [84, 98, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 1 sector0placement0abbabaaaaabaa_excluded sector0placement0abbabaaaaabab_excluded

private theorem sector0placement0abbabaaaaabb_excluded : Excluded (pack [84] [273] [98, 266] [266] [140, 161] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 10 15 17 15 17 10) (by decide +kernel)

private theorem sector0placement0abbabaaaaab_excluded : Excluded (pack [84] [273] [98, 266] [266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 7 sector0placement0abbabaaaaaba_excluded sector0placement0abbabaaaaabb_excluded

private theorem sector0placement0abbabaaaaa_excluded : Excluded (pack [84] [273] [98, 140, 266] [266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 1 sector0placement0abbabaaaaaa_excluded sector0placement0abbabaaaaab_excluded

private theorem sector0placement0abbabaaaab_excluded : Excluded (pack [84] [273] [84] [266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 0 (.split 5 2 (.split 4 4 (.split 4 8 (.split 5 4 (.split 5 6 (.split 4 1 (.split 5 0 (.double 5 13 15 10 16 10 11) (.double 8 12 16 17 16 17 12)) (.split 5 0 (.double 5 9 13 11 16 10 16) (.double 5 9 14 11 16 10 11))) (.double 7 13 14 17 14 17 13)) (.double 6 12 15 17 15 17 12)) (.double 5 10 16 17 16 17 10)) (.double 6 9 15 17 15 17 9)) (.double 5 11 16 17 16 17 11)) (.double 7 8 14 17 14 17 8)) (by decide +kernel)

private theorem sector0placement0abbabaaaa_excluded : Excluded (pack [84] [273] [84, 98, 140, 266] [266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 4 sector0placement0abbabaaaaa_excluded sector0placement0abbabaaaab_excluded

private theorem sector0placement0abbabaaabaa_excluded : Excluded (pack [84] [273] [161, 273] [266] [140, 161, 266, 273] [84, 98, 140, 266]) :=
  verify_sound (cert := .split 2 4 (.split 4 1 (.split 4 5 (.split 5 5 (.split 5 7 (.split 4 0 (.split 5 1 (.double 5 9 13 11 14 10 14) (.double 5 9 15 11 14 10 11)) (.split 5 1 (.double 5 13 16 10 14 10 11) (.double 8 12 14 17 14 17 12))) (.double 7 13 15 17 15 17 13)) (.double 6 12 16 17 16 17 12)) (.double 6 9 16 17 16 17 9)) (.double 7 8 15 17 15 17 8)) (.split 4 2 (.split 4 4 (.split 5 4 (.split 5 8 (.split 4 0 (.split 5 1 (.double 5 9 16 11 14 10 11) (.double 5 9 13 11 14 10 14)) (.split 5 1 (.double 8 12 14 17 14 17 12) (.double 5 13 15 10 14 10 11))) (.double 7 13 16 17 16 17 13)) (.double 6 12 15 17 15 17 12)) (.double 6 9 15 17 15 17 9)) (.double 7 8 16 17 16 17 8))) (by decide +kernel)

private theorem sector0placement0abbabaaabab_excluded : Excluded (pack [84] [273] [161, 273] [266] [140, 161, 266, 273] [161, 273]) :=
  verify_sound (cert := .double 5 11 14 17 14 17 11) (by decide +kernel)

private theorem sector0placement0abbabaaaba_excluded : Excluded (pack [84] [273] [161, 273] [266] [140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 0 sector0placement0abbabaaabaa_excluded sector0placement0abbabaaabab_excluded

private theorem sector0placement0abbabaaabb_excluded : Excluded (pack [84] [273] [161, 273] [266] [84, 98] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 10 14 17 14 17 10) (by decide +kernel)

private theorem sector0placement0abbabaaab_excluded : Excluded (pack [84] [273] [161, 273] [266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 6 sector0placement0abbabaaaba_excluded sector0placement0abbabaaabb_excluded

private theorem sector0placement0abbabaaa_excluded : Excluded (pack [84] [273] [84, 98, 140, 161, 266, 273] [266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector0placement0abbabaaaa_excluded sector0placement0abbabaaab_excluded

private theorem sector0placement0abbabaabaaa_excluded : Excluded (pack [84] [273] [140] [161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 1 (.split 5 2 (.split 4 3 (.split 4 8 (.split 5 3 (.split 5 7 (.split 4 0 (.split 5 0 (.double 5 8 12 11 16 10 16) (.double 5 8 14 11 16 10 11)) (.split 5 0 (.double 5 12 15 10 16 10 11) (.double 8 11 14 17 14 17 11))) (.double 7 13 15 17 15 17 13)) (.double 6 12 14 17 14 17 12)) (.double 5 10 16 17 16 17 10)) (.double 6 9 14 17 14 17 9)) (.double 5 11 16 17 16 17 11)) (.double 7 8 15 17 15 17 8)) (by decide +kernel)

private theorem sector0placement0abbabaabaabaa_excluded : Excluded (pack [84] [273] [98, 266] [161] [84, 98, 266, 273] [84, 140, 161, 273]) :=
  verify_sound (cert := .split 2 3 (.split 4 0 (.split 4 5 (.split 5 5 (.split 5 6 (.split 4 1 (.split 5 0 (.double 8 11 16 17 16 17 11) (.double 5 12 14 10 15 10 11)) (.split 5 0 (.double 5 8 16 11 15 10 11) (.double 5 8 12 11 15 10 15))) (.double 7 13 14 17 14 17 13)) (.double 6 12 16 17 16 17 12)) (.double 6 9 16 17 16 17 9)) (.double 7 8 14 17 14 17 8)) (.split 4 2 (.split 4 3 (.split 5 3 (.split 5 8 (.split 4 0 (.split 5 0 (.double 5 8 12 11 15 10 15) (.double 5 8 14 11 15 10 11)) (.split 5 0 (.double 5 12 16 10 15 10 11) (.double 8 11 14 17 14 17 11))) (.double 7 13 16 17 16 17 13)) (.double 6 12 14 17 14 17 12)) (.double 6 9 14 17 14 17 9)) (.double 7 8 16 17 16 17 8))) (by decide +kernel)

private theorem sector0placement0abbabaabaabab_excluded : Excluded (pack [84] [273] [98, 266] [161] [84, 98, 266, 273] [98, 266]) :=
  verify_sound (cert := .double 5 11 15 17 15 17 11) (by decide +kernel)

private theorem sector0placement0abbabaabaaba_excluded : Excluded (pack [84] [273] [98, 266] [161] [84, 98, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 1 sector0placement0abbabaabaabaa_excluded sector0placement0abbabaabaabab_excluded

private theorem sector0placement0abbabaabaabb_excluded : Excluded (pack [84] [273] [98, 266] [161] [140, 161] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 10 15 17 15 17 10) (by decide +kernel)

private theorem sector0placement0abbabaabaab_excluded : Excluded (pack [84] [273] [98, 266] [161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 7 sector0placement0abbabaabaaba_excluded sector0placement0abbabaabaabb_excluded

private theorem sector0placement0abbabaabaa_excluded : Excluded (pack [84] [273] [98, 140, 266] [161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 1 sector0placement0abbabaabaaa_excluded sector0placement0abbabaabaab_excluded

private theorem sector0placement0abbabaabab_excluded : Excluded (pack [84] [273] [84] [161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 0 (.split 5 2 (.split 4 4 (.split 4 8 (.split 5 4 (.split 5 6 (.split 4 1 (.split 5 0 (.double 5 8 15 11 16 10 11) (.double 5 8 12 11 16 10 16)) (.split 5 0 (.double 8 11 15 17 15 17 11) (.double 5 12 14 10 16 10 11))) (.double 7 13 14 17 14 17 13)) (.double 6 12 15 17 15 17 12)) (.double 5 10 16 17 16 17 10)) (.double 6 9 15 17 15 17 9)) (.double 5 11 16 17 16 17 11)) (.double 7 8 14 17 14 17 8)) (by decide +kernel)

private theorem sector0placement0abbabaaba_excluded : Excluded (pack [84] [273] [84, 98, 140, 266] [161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 4 sector0placement0abbabaabaa_excluded sector0placement0abbabaabab_excluded

private theorem sector0placement0abbabaabbaa_excluded : Excluded (pack [84] [273] [161, 273] [161] [140, 161, 266, 273] [84, 98, 140, 266]) :=
  verify_sound (cert := .split 2 4 (.split 4 1 (.split 4 5 (.split 5 5 (.split 5 7 (.split 4 0 (.split 5 1 (.double 8 11 16 17 16 17 11) (.double 5 12 15 10 14 10 11)) (.split 5 1 (.double 5 8 16 11 14 10 11) (.double 5 8 12 11 14 10 14))) (.double 7 13 15 17 15 17 13)) (.double 6 12 16 17 16 17 12)) (.double 6 9 16 17 16 17 9)) (.double 7 8 15 17 15 17 8)) (.split 4 2 (.split 4 4 (.split 5 4 (.split 5 8 (.split 4 0 (.split 5 1 (.double 5 12 16 10 14 10 11) (.double 8 11 15 17 15 17 11)) (.split 5 1 (.double 5 8 12 11 14 10 14) (.double 5 8 15 11 14 10 11))) (.double 7 13 16 17 16 17 13)) (.double 6 12 15 17 15 17 12)) (.double 6 9 15 17 15 17 9)) (.double 7 8 16 17 16 17 8))) (by decide +kernel)

private theorem sector0placement0abbabaabbab_excluded : Excluded (pack [84] [273] [161, 273] [161] [140, 161, 266, 273] [161, 273]) :=
  verify_sound (cert := .double 5 11 14 17 14 17 11) (by decide +kernel)

private theorem sector0placement0abbabaabba_excluded : Excluded (pack [84] [273] [161, 273] [161] [140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 0 sector0placement0abbabaabbaa_excluded sector0placement0abbabaabbab_excluded

private theorem sector0placement0abbabaabbb_excluded : Excluded (pack [84] [273] [161, 273] [161] [84, 98] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 10 14 17 14 17 10) (by decide +kernel)

private theorem sector0placement0abbabaabb_excluded : Excluded (pack [84] [273] [161, 273] [161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 6 sector0placement0abbabaabba_excluded sector0placement0abbabaabbb_excluded

private theorem sector0placement0abbabaab_excluded : Excluded (pack [84] [273] [84, 98, 140, 161, 266, 273] [161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector0placement0abbabaaba_excluded sector0placement0abbabaabb_excluded

private theorem sector0placement0abbabaa_excluded : Excluded (pack [84] [273] [84, 98, 140, 161, 266, 273] [161, 266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 0 sector0placement0abbabaaa_excluded sector0placement0abbabaab_excluded

private theorem sector0placement0abbabab_excluded : Excluded (pack [84] [273] [84, 98, 140, 161, 266, 273] [273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 6 9 12 17 12 17 9) (by decide +kernel)

private theorem sector0placement0abbaba_excluded : Excluded (pack [84] [273] [84, 98, 140, 161, 266, 273] [161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 4 sector0placement0abbabaa_excluded sector0placement0abbabab_excluded

private theorem sector0placement0abbabb_excluded : Excluded (pack [84] [273] [84, 98, 140, 161, 266, 273] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 7 8 13 17 13 17 8) (by decide +kernel)

private theorem sector0placement0abbab_excluded : Excluded (pack [84] [273] [84, 98, 140, 161, 266, 273] [140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 2 sector0placement0abbaba_excluded sector0placement0abbabb_excluded

private theorem sector0placement0abba_excluded : Excluded (pack [84] [161, 273] [84, 98, 140, 161, 266, 273] [140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 1 4 sector0placement0abbaa_excluded sector0placement0abbab_excluded

private theorem sector0placement0abbb_excluded : Excluded (pack [84] [161, 273] [84, 98, 140, 161, 266, 273] [84, 98] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 10 11 17 11 17 10) (by decide +kernel)

private theorem sector0placement0abb_excluded : Excluded (pack [84] [161, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 6 sector0placement0abba_excluded sector0placement0abbb_excluded

private theorem sector0placement0ab_excluded : Excluded (pack [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 1 0 sector0placement0aba_excluded sector0placement0abb_excluded

private theorem sector0placement0a_excluded : Excluded (pack [84, 98, 140, 266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 0 4 sector0placement0aa_excluded sector0placement0ab_excluded

private theorem sector0placement0baaaaaaaaaaa_excluded : Excluded (pack [161] [140] [140] [266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 2 (.split 5 0 (.split 4 4 (.split 4 6 (.split 5 4 (.split 5 8 (.split 4 0 (.split 5 1 (.double 5 10 15 13 16 8 13) (.double 5 10 12 13 16 8 16)) (.split 5 1 (.double 8 12 14 17 14 17 12) (.double 5 12 14 8 16 8 13))) (.double 5 13 16 17 16 17 13)) (.double 7 12 15 17 15 17 12)) (.double 6 10 14 17 14 17 10)) (.double 7 9 15 17 15 17 9)) (.double 6 11 14 17 14 17 11)) (.double 5 8 16 17 16 17 8)) (by decide +kernel)

private theorem sector0placement0baaaaaaaaaabaa_excluded : Excluded (pack [161] [140] [98, 266] [266] [84, 140, 161, 273] [84, 98, 266, 273]) :=
  verify_sound (cert := .split 2 3 (.split 4 3 (.split 4 8 (.split 5 2 (.split 5 3 (.split 4 0 (.split 5 0 (.double 8 12 16 17 16 17 12) (.double 5 12 16 8 15 8 13)) (.split 5 0 (.double 5 10 14 13 15 8 13) (.double 5 10 12 13 15 8 15))) (.double 7 12 14 17 14 17 12)) (.double 6 11 16 17 16 17 11)) (.double 6 10 16 17 16 17 10)) (.double 7 9 14 17 14 17 9)) (.split 4 5 (.split 4 6 (.split 5 0 (.split 5 5 (.split 4 0 (.split 5 1 (.double 5 10 12 13 15 8 15) (.double 5 10 16 13 15 8 13)) (.split 5 1 (.double 5 12 14 8 15 8 13) (.double 8 12 14 17 14 17 12))) (.double 7 12 16 17 16 17 12)) (.double 6 11 14 17 14 17 11)) (.double 6 10 14 17 14 17 10)) (.double 7 9 16 17 16 17 9))) (by decide +kernel)

private theorem sector0placement0baaaaaaaaaabab_excluded : Excluded (pack [161] [140] [98, 266] [266] [84, 140, 161, 273] [140, 161]) :=
  verify_sound (cert := .double 5 13 15 17 15 17 13) (by decide +kernel)

private theorem sector0placement0baaaaaaaaaaba_excluded : Excluded (pack [161] [140] [98, 266] [266] [84, 140, 161, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 7 sector0placement0baaaaaaaaaabaa_excluded sector0placement0baaaaaaaaaabab_excluded

private theorem sector0placement0baaaaaaaaaabb_excluded : Excluded (pack [161] [140] [98, 266] [266] [98, 266] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 8 15 17 15 17 8) (by decide +kernel)

private theorem sector0placement0baaaaaaaaaab_excluded : Excluded (pack [161] [140] [98, 266] [266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 1 sector0placement0baaaaaaaaaaba_excluded sector0placement0baaaaaaaaaabb_excluded

private theorem sector0placement0baaaaaaaaaa_excluded : Excluded (pack [161] [140] [98, 140, 266] [266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 1 sector0placement0baaaaaaaaaaa_excluded sector0placement0baaaaaaaaaab_excluded

private theorem sector0placement0baaaaaaaaab_excluded : Excluded (pack [161] [140] [84] [266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 2 (.split 5 1 (.split 4 3 (.split 4 7 (.split 5 3 (.split 5 8 (.split 4 0 (.split 5 0 (.double 8 12 15 17 15 17 12) (.double 5 12 15 8 16 8 13)) (.split 5 0 (.double 5 10 14 13 16 8 13) (.double 5 10 12 13 16 8 16))) (.double 5 13 16 17 16 17 13)) (.double 7 12 14 17 14 17 12)) (.double 6 10 15 17 15 17 10)) (.double 7 9 14 17 14 17 9)) (.double 6 11 15 17 15 17 11)) (.double 5 8 16 17 16 17 8)) (by decide +kernel)

private theorem sector0placement0baaaaaaaaa_excluded : Excluded (pack [161] [140] [84, 98, 140, 266] [266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 4 sector0placement0baaaaaaaaaa_excluded sector0placement0baaaaaaaaab_excluded

private theorem sector0placement0baaaaaaaabaa_excluded : Excluded (pack [161] [140] [161, 273] [266] [84, 98, 140, 266] [140, 161, 266, 273]) :=
  verify_sound (cert := .split 2 4 (.split 4 4 (.split 4 8 (.split 5 2 (.split 5 4 (.split 4 1 (.split 5 0 (.double 5 12 16 8 14 8 13) (.double 8 12 16 17 16 17 12)) (.split 5 0 (.double 5 10 12 13 14 8 14) (.double 5 10 15 13 14 8 13))) (.double 7 12 15 17 15 17 12)) (.double 6 11 16 17 16 17 11)) (.double 6 10 16 17 16 17 10)) (.double 7 9 15 17 15 17 9)) (.split 4 5 (.split 4 7 (.split 5 1 (.split 5 5 (.split 4 1 (.split 5 0 (.double 5 10 12 13 14 8 14) (.double 5 10 16 13 14 8 13)) (.split 5 0 (.double 5 12 15 8 14 8 13) (.double 8 12 15 17 15 17 12))) (.double 7 12 16 17 16 17 12)) (.double 6 11 15 17 15 17 11)) (.double 6 10 15 17 15 17 10)) (.double 7 9 16 17 16 17 9))) (by decide +kernel)

private theorem sector0placement0baaaaaaaabab_excluded : Excluded (pack [161] [140] [161, 273] [266] [84, 98, 140, 266] [84, 98]) :=
  verify_sound (cert := .double 5 13 14 17 14 17 13) (by decide +kernel)

private theorem sector0placement0baaaaaaaaba_excluded : Excluded (pack [161] [140] [161, 273] [266] [84, 98, 140, 266] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 6 sector0placement0baaaaaaaabaa_excluded sector0placement0baaaaaaaabab_excluded

private theorem sector0placement0baaaaaaaabb_excluded : Excluded (pack [161] [140] [161, 273] [266] [161, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 8 14 17 14 17 8) (by decide +kernel)

private theorem sector0placement0baaaaaaaab_excluded : Excluded (pack [161] [140] [161, 273] [266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 0 sector0placement0baaaaaaaaba_excluded sector0placement0baaaaaaaabb_excluded

private theorem sector0placement0baaaaaaaa_excluded : Excluded (pack [161] [140] [84, 98, 140, 161, 266, 273] [266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector0placement0baaaaaaaaa_excluded sector0placement0baaaaaaaab_excluded

private theorem sector0placement0baaaaaaabaaa_excluded : Excluded (pack [161] [140] [140] [161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 2 (.split 5 0 (.split 4 4 (.split 4 6 (.split 5 4 (.split 5 8 (.split 4 0 (.split 5 1 (.double 5 11 15 8 16 8 13) (.double 8 11 15 17 15 17 11)) (.split 5 1 (.double 5 9 11 13 16 8 16) (.double 5 9 14 13 16 8 13))) (.double 5 13 16 17 16 17 13)) (.double 7 12 15 17 15 17 12)) (.double 6 10 14 17 14 17 10)) (.double 7 9 15 17 15 17 9)) (.double 6 11 14 17 14 17 11)) (.double 5 8 16 17 16 17 8)) (by decide +kernel)

private theorem sector0placement0baaaaaaabaabaa_excluded : Excluded (pack [161] [140] [98, 266] [161] [84, 140, 161, 273] [84, 98, 266, 273]) :=
  verify_sound (cert := .split 2 3 (.split 4 3 (.split 4 8 (.split 5 2 (.split 5 3 (.split 4 0 (.split 5 0 (.double 5 9 11 13 15 8 15) (.double 5 9 16 13 15 8 13)) (.split 5 0 (.double 5 11 14 8 15 8 13) (.double 8 11 14 17 14 17 11))) (.double 7 12 14 17 14 17 12)) (.double 6 11 16 17 16 17 11)) (.double 6 10 16 17 16 17 10)) (.double 7 9 14 17 14 17 9)) (.split 4 5 (.split 4 6 (.split 5 0 (.split 5 5 (.split 4 0 (.split 5 1 (.double 8 11 16 17 16 17 11) (.double 5 11 16 8 15 8 13)) (.split 5 1 (.double 5 9 14 13 15 8 13) (.double 5 9 11 13 15 8 15))) (.double 7 12 16 17 16 17 12)) (.double 6 11 14 17 14 17 11)) (.double 6 10 14 17 14 17 10)) (.double 7 9 16 17 16 17 9))) (by decide +kernel)

private theorem sector0placement0baaaaaaabaabab_excluded : Excluded (pack [161] [140] [98, 266] [161] [84, 140, 161, 273] [140, 161]) :=
  verify_sound (cert := .double 5 13 15 17 15 17 13) (by decide +kernel)

private theorem sector0placement0baaaaaaabaaba_excluded : Excluded (pack [161] [140] [98, 266] [161] [84, 140, 161, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 7 sector0placement0baaaaaaabaabaa_excluded sector0placement0baaaaaaabaabab_excluded

private theorem sector0placement0baaaaaaabaabb_excluded : Excluded (pack [161] [140] [98, 266] [161] [98, 266] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 8 15 17 15 17 8) (by decide +kernel)

private theorem sector0placement0baaaaaaabaab_excluded : Excluded (pack [161] [140] [98, 266] [161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 1 sector0placement0baaaaaaabaaba_excluded sector0placement0baaaaaaabaabb_excluded

private theorem sector0placement0baaaaaaabaa_excluded : Excluded (pack [161] [140] [98, 140, 266] [161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 1 sector0placement0baaaaaaabaaa_excluded sector0placement0baaaaaaabaab_excluded

private theorem sector0placement0baaaaaaabab_excluded : Excluded (pack [161] [140] [84] [161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 2 (.split 5 1 (.split 4 3 (.split 4 7 (.split 5 3 (.split 5 8 (.split 4 0 (.split 5 0 (.double 5 9 11 13 16 8 16) (.double 5 9 15 13 16 8 13)) (.split 5 0 (.double 5 11 14 8 16 8 13) (.double 8 11 14 17 14 17 11))) (.double 5 13 16 17 16 17 13)) (.double 7 12 14 17 14 17 12)) (.double 6 10 15 17 15 17 10)) (.double 7 9 14 17 14 17 9)) (.double 6 11 15 17 15 17 11)) (.double 5 8 16 17 16 17 8)) (by decide +kernel)

private theorem sector0placement0baaaaaaaba_excluded : Excluded (pack [161] [140] [84, 98, 140, 266] [161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 4 sector0placement0baaaaaaabaa_excluded sector0placement0baaaaaaabab_excluded

private theorem sector0placement0baaaaaaabbaa_excluded : Excluded (pack [161] [140] [161, 273] [161] [84, 98, 140, 266] [140, 161, 266, 273]) :=
  verify_sound (cert := .split 2 4 (.split 4 4 (.split 4 8 (.split 5 2 (.split 5 4 (.split 4 1 (.split 5 0 (.double 5 9 16 13 14 8 13) (.double 5 9 11 13 14 8 14)) (.split 5 0 (.double 8 11 15 17 15 17 11) (.double 5 11 15 8 14 8 13))) (.double 7 12 15 17 15 17 12)) (.double 6 11 16 17 16 17 11)) (.double 6 10 16 17 16 17 10)) (.double 7 9 15 17 15 17 9)) (.split 4 5 (.split 4 7 (.split 5 1 (.split 5 5 (.split 4 1 (.split 5 0 (.double 8 11 16 17 16 17 11) (.double 5 11 16 8 14 8 13)) (.split 5 0 (.double 5 9 15 13 14 8 13) (.double 5 9 11 13 14 8 14))) (.double 7 12 16 17 16 17 12)) (.double 6 11 15 17 15 17 11)) (.double 6 10 15 17 15 17 10)) (.double 7 9 16 17 16 17 9))) (by decide +kernel)

private theorem sector0placement0baaaaaaabbab_excluded : Excluded (pack [161] [140] [161, 273] [161] [84, 98, 140, 266] [84, 98]) :=
  verify_sound (cert := .double 5 13 14 17 14 17 13) (by decide +kernel)

private theorem sector0placement0baaaaaaabba_excluded : Excluded (pack [161] [140] [161, 273] [161] [84, 98, 140, 266] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 6 sector0placement0baaaaaaabbaa_excluded sector0placement0baaaaaaabbab_excluded

private theorem sector0placement0baaaaaaabbb_excluded : Excluded (pack [161] [140] [161, 273] [161] [161, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 8 14 17 14 17 8) (by decide +kernel)

private theorem sector0placement0baaaaaaabb_excluded : Excluded (pack [161] [140] [161, 273] [161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 0 sector0placement0baaaaaaabba_excluded sector0placement0baaaaaaabbb_excluded

private theorem sector0placement0baaaaaaab_excluded : Excluded (pack [161] [140] [84, 98, 140, 161, 266, 273] [161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector0placement0baaaaaaaba_excluded sector0placement0baaaaaaabb_excluded

private theorem sector0placement0baaaaaaa_excluded : Excluded (pack [161] [140] [84, 98, 140, 161, 266, 273] [161, 266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 0 sector0placement0baaaaaaaa_excluded sector0placement0baaaaaaab_excluded

private theorem sector0placement0baaaaaab_excluded : Excluded (pack [161] [140] [84, 98, 140, 161, 266, 273] [98] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 6 10 11 17 11 17 10) (by decide +kernel)

private theorem sector0placement0baaaaaa_excluded : Excluded (pack [161] [140] [84, 98, 140, 161, 266, 273] [98, 161, 266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 6 sector0placement0baaaaaaa_excluded sector0placement0baaaaaab_excluded

private theorem sector0placement0baaaaab_excluded : Excluded (pack [161] [140] [84, 98, 140, 161, 266, 273] [273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 7 9 12 17 12 17 9) (by decide +kernel)

private theorem sector0placement0baaaaa_excluded : Excluded (pack [161] [140] [84, 98, 140, 161, 266, 273] [98, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 4 sector0placement0baaaaaa_excluded sector0placement0baaaaab_excluded

private theorem sector0placement0baaaab_excluded : Excluded (pack [161] [140] [84, 98, 140, 161, 266, 273] [84, 140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 8 13 17 13 17 8) (by decide +kernel)

private theorem sector0placement0baaaa_excluded : Excluded (pack [161] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 2 sector0placement0baaaaa_excluded sector0placement0baaaab_excluded

private theorem sector0placement0baaabaaaaaaaa_excluded : Excluded (pack [161] [98] [140] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 2 (.split 5 1 (.split 4 4 (.split 4 6 (.split 5 5 (.split 5 6 (.split 4 0 (.split 5 0 (.double 8 13 15 17 15 17 13) (.double 5 13 15 8 16 8 12)) (.split 5 0 (.double 5 9 14 12 16 8 12) (.double 5 9 13 12 16 8 16))) (.double 6 13 14 17 14 17 13)) (.double 5 12 16 17 16 17 12)) (.double 6 10 14 17 14 17 10)) (.double 7 9 15 17 15 17 9)) (.double 7 11 15 17 15 17 11)) (.double 5 8 16 17 16 17 8)) (by decide +kernel)

private theorem sector0placement0baaabaaaaaaabaa_excluded : Excluded (pack [161] [98] [98, 266] [84] [84, 140, 161, 273] [98, 140, 161, 266]) :=
  verify_sound (cert := .split 2 3 (.split 4 3 (.split 4 8 (.split 5 0 (.split 5 8 (.split 4 0 (.split 5 1 (.double 5 9 13 12 15 8 15) (.double 5 9 16 12 15 8 12)) (.split 5 1 (.double 5 13 14 8 15 8 12) (.double 8 13 14 17 14 17 13))) (.double 6 13 16 17 16 17 13)) (.double 7 11 14 17 14 17 11)) (.double 6 10 16 17 16 17 10)) (.double 7 9 14 17 14 17 9)) (.split 4 5 (.split 4 6 (.split 5 2 (.split 5 6 (.split 4 0 (.split 5 0 (.double 8 13 16 17 16 17 13) (.double 5 13 16 8 15 8 12)) (.split 5 0 (.double 5 9 14 12 15 8 12) (.double 5 9 13 12 15 8 15))) (.double 6 13 14 17 14 17 13)) (.double 7 11 16 17 16 17 11)) (.double 6 10 14 17 14 17 10)) (.double 7 9 16 17 16 17 9))) (by decide +kernel)

private theorem sector0placement0baaabaaaaaaabab_excluded : Excluded (pack [161] [98] [98, 266] [84] [84, 140, 161, 273] [84, 273]) :=
  verify_sound (cert := .double 5 12 15 17 15 17 12) (by decide +kernel)

private theorem sector0placement0baaabaaaaaaaba_excluded : Excluded (pack [161] [98] [98, 266] [84] [84, 140, 161, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 4 sector0placement0baaabaaaaaaabaa_excluded sector0placement0baaabaaaaaaabab_excluded

private theorem sector0placement0baaabaaaaaaabb_excluded : Excluded (pack [161] [98] [98, 266] [84] [98, 266] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 8 15 17 15 17 8) (by decide +kernel)

private theorem sector0placement0baaabaaaaaaab_excluded : Excluded (pack [161] [98] [98, 266] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 1 sector0placement0baaabaaaaaaaba_excluded sector0placement0baaabaaaaaaabb_excluded

private theorem sector0placement0baaabaaaaaaa_excluded : Excluded (pack [161] [98] [98, 140, 266] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 1 sector0placement0baaabaaaaaaaa_excluded sector0placement0baaabaaaaaaab_excluded

private theorem sector0placement0baaabaaaaaab_excluded : Excluded (pack [161] [98] [84] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 2 (.split 5 0 (.split 4 3 (.split 4 7 (.split 5 5 (.split 5 7 (.split 4 0 (.split 5 1 (.double 5 9 15 12 16 8 12) (.double 5 9 13 12 16 8 16)) (.split 5 1 (.double 8 13 14 17 14 17 13) (.double 5 13 14 8 16 8 12))) (.double 6 13 15 17 15 17 13)) (.double 5 12 16 17 16 17 12)) (.double 6 10 15 17 15 17 10)) (.double 7 9 14 17 14 17 9)) (.double 7 11 14 17 14 17 11)) (.double 5 8 16 17 16 17 8)) (by decide +kernel)

private theorem sector0placement0baaabaaaaaa_excluded : Excluded (pack [161] [98] [84, 98, 140, 266] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 4 sector0placement0baaabaaaaaaa_excluded sector0placement0baaabaaaaaab_excluded

private theorem sector0placement0baaabaaaaabaa_excluded : Excluded (pack [161] [98] [161, 273] [84] [84, 98, 140, 266] [84, 98, 161, 273]) :=
  verify_sound (cert := .split 2 4 (.split 4 4 (.split 4 8 (.split 5 1 (.split 5 8 (.split 4 1 (.split 5 0 (.double 5 9 13 12 14 8 14) (.double 5 9 16 12 14 8 12)) (.split 5 0 (.double 5 13 15 8 14 8 12) (.double 8 13 15 17 15 17 13))) (.double 6 13 16 17 16 17 13)) (.double 7 11 15 17 15 17 11)) (.double 6 10 16 17 16 17 10)) (.double 7 9 15 17 15 17 9)) (.split 4 5 (.split 4 7 (.split 5 2 (.split 5 7 (.split 4 1 (.split 5 0 (.double 5 13 16 8 14 8 12) (.double 8 13 16 17 16 17 13)) (.split 5 0 (.double 5 9 13 12 14 8 14) (.double 5 9 15 12 14 8 12))) (.double 6 13 15 17 15 17 13)) (.double 7 11 16 17 16 17 11)) (.double 6 10 15 17 15 17 10)) (.double 7 9 16 17 16 17 9))) (by decide +kernel)

private theorem sector0placement0baaabaaaaabab_excluded : Excluded (pack [161] [98] [161, 273] [84] [84, 98, 140, 266] [140, 266]) :=
  verify_sound (cert := .double 5 12 14 17 14 17 12) (by decide +kernel)

private theorem sector0placement0baaabaaaaaba_excluded : Excluded (pack [161] [98] [161, 273] [84] [84, 98, 140, 266] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 3 sector0placement0baaabaaaaabaa_excluded sector0placement0baaabaaaaabab_excluded

private theorem sector0placement0baaabaaaaabb_excluded : Excluded (pack [161] [98] [161, 273] [84] [161, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 8 14 17 14 17 8) (by decide +kernel)

private theorem sector0placement0baaabaaaaab_excluded : Excluded (pack [161] [98] [161, 273] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 0 sector0placement0baaabaaaaaba_excluded sector0placement0baaabaaaaabb_excluded

private theorem sector0placement0baaabaaaaa_excluded : Excluded (pack [161] [98] [84, 98, 140, 161, 266, 273] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector0placement0baaabaaaaaa_excluded sector0placement0baaabaaaaab_excluded

private theorem sector0placement0baaabaaaabaaa_excluded : Excluded (pack [161] [98] [140] [161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 2 (.split 5 1 (.split 4 4 (.split 4 6 (.split 5 5 (.split 5 6 (.split 4 0 (.split 5 0 (.double 5 10 11 12 16 8 16) (.double 5 10 15 12 16 8 12)) (.split 5 0 (.double 5 11 14 8 16 8 12) (.double 8 11 14 17 14 17 11))) (.double 6 13 14 17 14 17 13)) (.double 5 12 16 17 16 17 12)) (.double 6 10 14 17 14 17 10)) (.double 7 9 15 17 15 17 9)) (.double 7 11 15 17 15 17 11)) (.double 5 8 16 17 16 17 8)) (by decide +kernel)

private theorem sector0placement0baaabaaaabaabaa_excluded : Excluded (pack [161] [98] [98, 266] [161] [84, 140, 161, 273] [98, 140, 161, 266]) :=
  verify_sound (cert := .split 2 3 (.split 4 3 (.split 4 8 (.split 5 0 (.split 5 8 (.split 4 0 (.split 5 1 (.double 8 11 16 17 16 17 11) (.double 5 11 16 8 15 8 12)) (.split 5 1 (.double 5 10 14 12 15 8 12) (.double 5 10 11 12 15 8 15))) (.double 6 13 16 17 16 17 13)) (.double 7 11 14 17 14 17 11)) (.double 6 10 16 17 16 17 10)) (.double 7 9 14 17 14 17 9)) (.split 4 5 (.split 4 6 (.split 5 2 (.split 5 6 (.split 4 0 (.split 5 0 (.double 5 10 11 12 15 8 15) (.double 5 10 16 12 15 8 12)) (.split 5 0 (.double 5 11 14 8 15 8 12) (.double 8 11 14 17 14 17 11))) (.double 6 13 14 17 14 17 13)) (.double 7 11 16 17 16 17 11)) (.double 6 10 14 17 14 17 10)) (.double 7 9 16 17 16 17 9))) (by decide +kernel)

private theorem sector0placement0baaabaaaabaabab_excluded : Excluded (pack [161] [98] [98, 266] [161] [84, 140, 161, 273] [84, 273]) :=
  verify_sound (cert := .double 5 12 15 17 15 17 12) (by decide +kernel)

private theorem sector0placement0baaabaaaabaaba_excluded : Excluded (pack [161] [98] [98, 266] [161] [84, 140, 161, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 4 sector0placement0baaabaaaabaabaa_excluded sector0placement0baaabaaaabaabab_excluded

private theorem sector0placement0baaabaaaabaabb_excluded : Excluded (pack [161] [98] [98, 266] [161] [98, 266] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 8 15 17 15 17 8) (by decide +kernel)

private theorem sector0placement0baaabaaaabaab_excluded : Excluded (pack [161] [98] [98, 266] [161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 1 sector0placement0baaabaaaabaaba_excluded sector0placement0baaabaaaabaabb_excluded

private theorem sector0placement0baaabaaaabaa_excluded : Excluded (pack [161] [98] [98, 140, 266] [161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 1 sector0placement0baaabaaaabaaa_excluded sector0placement0baaabaaaabaab_excluded

private theorem sector0placement0baaabaaaabab_excluded : Excluded (pack [161] [98] [84] [161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 2 (.split 5 0 (.split 4 3 (.split 4 7 (.split 5 5 (.split 5 7 (.split 4 0 (.split 5 1 (.double 5 11 15 8 16 8 12) (.double 8 11 15 17 15 17 11)) (.split 5 1 (.double 5 10 11 12 16 8 16) (.double 5 10 14 12 16 8 12))) (.double 6 13 15 17 15 17 13)) (.double 5 12 16 17 16 17 12)) (.double 6 10 15 17 15 17 10)) (.double 7 9 14 17 14 17 9)) (.double 7 11 14 17 14 17 11)) (.double 5 8 16 17 16 17 8)) (by decide +kernel)

private theorem sector0placement0baaabaaaaba_excluded : Excluded (pack [161] [98] [84, 98, 140, 266] [161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 4 sector0placement0baaabaaaabaa_excluded sector0placement0baaabaaaabab_excluded

private theorem sector0placement0baaabaaaabbaa_excluded : Excluded (pack [161] [98] [161, 273] [161] [84, 98, 140, 266] [84, 98, 161, 273]) :=
  verify_sound (cert := .split 2 4 (.split 4 4 (.split 4 8 (.split 5 1 (.split 5 8 (.split 4 1 (.split 5 0 (.double 8 11 16 17 16 17 11) (.double 5 11 16 8 14 8 12)) (.split 5 0 (.double 5 10 15 12 14 8 12) (.double 5 10 11 12 14 8 14))) (.double 6 13 16 17 16 17 13)) (.double 7 11 15 17 15 17 11)) (.double 6 10 16 17 16 17 10)) (.double 7 9 15 17 15 17 9)) (.split 4 5 (.split 4 7 (.split 5 2 (.split 5 7 (.split 4 1 (.split 5 0 (.double 5 10 16 12 14 8 12) (.double 5 10 11 12 14 8 14)) (.split 5 0 (.double 8 11 15 17 15 17 11) (.double 5 11 15 8 14 8 12))) (.double 6 13 15 17 15 17 13)) (.double 7 11 16 17 16 17 11)) (.double 6 10 15 17 15 17 10)) (.double 7 9 16 17 16 17 9))) (by decide +kernel)

private theorem sector0placement0baaabaaaabbab_excluded : Excluded (pack [161] [98] [161, 273] [161] [84, 98, 140, 266] [140, 266]) :=
  verify_sound (cert := .double 5 12 14 17 14 17 12) (by decide +kernel)

private theorem sector0placement0baaabaaaabba_excluded : Excluded (pack [161] [98] [161, 273] [161] [84, 98, 140, 266] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 3 sector0placement0baaabaaaabbaa_excluded sector0placement0baaabaaaabbab_excluded

private theorem sector0placement0baaabaaaabbb_excluded : Excluded (pack [161] [98] [161, 273] [161] [161, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 8 14 17 14 17 8) (by decide +kernel)

private theorem sector0placement0baaabaaaabb_excluded : Excluded (pack [161] [98] [161, 273] [161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 0 sector0placement0baaabaaaabba_excluded sector0placement0baaabaaaabbb_excluded

private theorem sector0placement0baaabaaaab_excluded : Excluded (pack [161] [98] [84, 98, 140, 161, 266, 273] [161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector0placement0baaabaaaaba_excluded sector0placement0baaabaaaabb_excluded

private theorem sector0placement0baaabaaaa_excluded : Excluded (pack [161] [98] [84, 98, 140, 161, 266, 273] [84, 161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 0 sector0placement0baaabaaaaa_excluded sector0placement0baaabaaaab_excluded

private theorem sector0placement0baaabaaab_excluded : Excluded (pack [161] [98] [84, 98, 140, 161, 266, 273] [273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 6 10 13 17 13 17 10) (by decide +kernel)

private theorem sector0placement0baaabaaa_excluded : Excluded (pack [161] [98] [84, 98, 140, 161, 266, 273] [84, 161, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 8 sector0placement0baaabaaaa_excluded sector0placement0baaabaaab_excluded

private theorem sector0placement0baaabaab_excluded : Excluded (pack [161] [98] [84, 98, 140, 161, 266, 273] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 7 9 11 17 11 17 9) (by decide +kernel)

private theorem sector0placement0baaabaa_excluded : Excluded (pack [161] [98] [84, 98, 140, 161, 266, 273] [84, 140, 161, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 3 sector0placement0baaabaaa_excluded sector0placement0baaabaab_excluded

private theorem sector0placement0baaababaaaaaa_excluded : Excluded (pack [161] [266] [140] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 2 (.split 5 0 (.split 4 4 (.split 4 6 (.split 5 5 (.split 5 7 (.split 4 0 (.split 5 1 (.double 5 10 15 12 16 8 12) (.double 5 10 13 12 16 8 16)) (.split 5 1 (.double 8 13 14 17 14 17 13) (.double 5 13 14 8 16 8 12))) (.double 7 13 15 17 15 17 13)) (.double 5 12 16 17 16 17 12)) (.double 6 10 14 17 14 17 10)) (.double 7 9 15 17 15 17 9)) (.double 6 11 14 17 14 17 11)) (.double 5 8 16 17 16 17 8)) (by decide +kernel)

private theorem sector0placement0baaababaaaaabaa_excluded : Excluded (pack [161] [266] [98, 266] [140] [84, 140, 161, 273] [98, 140, 161, 266]) :=
  verify_sound (cert := .split 2 3 (.split 4 3 (.split 4 8 (.split 5 2 (.split 5 6 (.split 4 0 (.split 5 0 (.double 8 13 16 17 16 17 13) (.double 5 13 16 8 15 8 12)) (.split 5 0 (.double 5 10 14 12 15 8 12) (.double 5 10 13 12 15 8 15))) (.double 7 13 14 17 14 17 13)) (.double 6 11 16 17 16 17 11)) (.double 6 10 16 17 16 17 10)) (.double 7 9 14 17 14 17 9)) (.split 4 5 (.split 4 6 (.split 5 0 (.split 5 8 (.split 4 0 (.split 5 1 (.double 5 10 13 12 15 8 15) (.double 5 10 16 12 15 8 12)) (.split 5 1 (.double 5 13 14 8 15 8 12) (.double 8 13 14 17 14 17 13))) (.double 7 13 16 17 16 17 13)) (.double 6 11 14 17 14 17 11)) (.double 6 10 14 17 14 17 10)) (.double 7 9 16 17 16 17 9))) (by decide +kernel)

private theorem sector0placement0baaababaaaaabab_excluded : Excluded (pack [161] [266] [98, 266] [140] [84, 140, 161, 273] [84, 273]) :=
  verify_sound (cert := .double 5 12 15 17 15 17 12) (by decide +kernel)

private theorem sector0placement0baaababaaaaaba_excluded : Excluded (pack [161] [266] [98, 266] [140] [84, 140, 161, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 4 sector0placement0baaababaaaaabaa_excluded sector0placement0baaababaaaaabab_excluded

private theorem sector0placement0baaababaaaaabb_excluded : Excluded (pack [161] [266] [98, 266] [140] [98, 266] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 8 15 17 15 17 8) (by decide +kernel)

private theorem sector0placement0baaababaaaaab_excluded : Excluded (pack [161] [266] [98, 266] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 1 sector0placement0baaababaaaaaba_excluded sector0placement0baaababaaaaabb_excluded

private theorem sector0placement0baaababaaaaa_excluded : Excluded (pack [161] [266] [98, 140, 266] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 1 sector0placement0baaababaaaaaa_excluded sector0placement0baaababaaaaab_excluded

private theorem sector0placement0baaababaaaab_excluded : Excluded (pack [161] [266] [84] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 2 (.split 5 1 (.split 4 3 (.split 4 7 (.split 5 5 (.split 5 6 (.split 4 0 (.split 5 0 (.double 8 13 15 17 15 17 13) (.double 5 13 15 8 16 8 12)) (.split 5 0 (.double 5 10 14 12 16 8 12) (.double 5 10 13 12 16 8 16))) (.double 7 13 14 17 14 17 13)) (.double 5 12 16 17 16 17 12)) (.double 6 10 15 17 15 17 10)) (.double 7 9 14 17 14 17 9)) (.double 6 11 15 17 15 17 11)) (.double 5 8 16 17 16 17 8)) (by decide +kernel)

private theorem sector0placement0baaababaaaa_excluded : Excluded (pack [161] [266] [84, 98, 140, 266] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 4 sector0placement0baaababaaaaa_excluded sector0placement0baaababaaaab_excluded

private theorem sector0placement0baaababaaabaa_excluded : Excluded (pack [161] [266] [161, 273] [140] [84, 98, 140, 266] [84, 98, 161, 273]) :=
  verify_sound (cert := .split 2 4 (.split 4 4 (.split 4 8 (.split 5 2 (.split 5 7 (.split 4 1 (.split 5 0 (.double 5 13 16 8 14 8 12) (.double 8 13 16 17 16 17 13)) (.split 5 0 (.double 5 10 13 12 14 8 14) (.double 5 10 15 12 14 8 12))) (.double 7 13 15 17 15 17 13)) (.double 6 11 16 17 16 17 11)) (.double 6 10 16 17 16 17 10)) (.double 7 9 15 17 15 17 9)) (.split 4 5 (.split 4 7 (.split 5 1 (.split 5 8 (.split 4 1 (.split 5 0 (.double 5 10 13 12 14 8 14) (.double 5 10 16 12 14 8 12)) (.split 5 0 (.double 5 13 15 8 14 8 12) (.double 8 13 15 17 15 17 13))) (.double 7 13 16 17 16 17 13)) (.double 6 11 15 17 15 17 11)) (.double 6 10 15 17 15 17 10)) (.double 7 9 16 17 16 17 9))) (by decide +kernel)

private theorem sector0placement0baaababaaabab_excluded : Excluded (pack [161] [266] [161, 273] [140] [84, 98, 140, 266] [140, 266]) :=
  verify_sound (cert := .double 5 12 14 17 14 17 12) (by decide +kernel)

private theorem sector0placement0baaababaaaba_excluded : Excluded (pack [161] [266] [161, 273] [140] [84, 98, 140, 266] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 3 sector0placement0baaababaaabaa_excluded sector0placement0baaababaaabab_excluded

private theorem sector0placement0baaababaaabb_excluded : Excluded (pack [161] [266] [161, 273] [140] [161, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 8 14 17 14 17 8) (by decide +kernel)

private theorem sector0placement0baaababaaab_excluded : Excluded (pack [161] [266] [161, 273] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 0 sector0placement0baaababaaaba_excluded sector0placement0baaababaaabb_excluded

private theorem sector0placement0baaababaaa_excluded : Excluded (pack [161] [266] [84, 98, 140, 161, 266, 273] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector0placement0baaababaaaa_excluded sector0placement0baaababaaab_excluded

private theorem sector0placement0baaababaabaaa_excluded : Excluded (pack [161] [266] [140] [273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 2 (.split 5 0 (.split 4 4 (.split 4 6 (.split 5 5 (.split 5 7 (.split 4 0 (.split 5 1 (.double 5 11 15 8 16 8 12) (.double 8 11 15 17 15 17 11)) (.split 5 1 (.double 5 9 11 12 16 8 16) (.double 5 9 14 12 16 8 12))) (.double 7 13 15 17 15 17 13)) (.double 5 12 16 17 16 17 12)) (.double 6 10 14 17 14 17 10)) (.double 7 9 15 17 15 17 9)) (.double 6 11 14 17 14 17 11)) (.double 5 8 16 17 16 17 8)) (by decide +kernel)

private theorem sector0placement0baaababaabaabaa_excluded : Excluded (pack [161] [266] [98, 266] [273] [84, 140, 161, 273] [98, 140, 161, 266]) :=
  verify_sound (cert := .split 2 3 (.split 4 3 (.split 4 8 (.split 5 2 (.split 5 6 (.split 4 0 (.split 5 0 (.double 5 9 11 12 15 8 15) (.double 5 9 16 12 15 8 12)) (.split 5 0 (.double 5 11 14 8 15 8 12) (.double 8 11 14 17 14 17 11))) (.double 7 13 14 17 14 17 13)) (.double 6 11 16 17 16 17 11)) (.double 6 10 16 17 16 17 10)) (.double 7 9 14 17 14 17 9)) (.split 4 5 (.split 4 6 (.split 5 0 (.split 5 8 (.split 4 0 (.split 5 1 (.double 8 11 16 17 16 17 11) (.double 5 11 16 8 15 8 12)) (.split 5 1 (.double 5 9 14 12 15 8 12) (.double 5 9 11 12 15 8 15))) (.double 7 13 16 17 16 17 13)) (.double 6 11 14 17 14 17 11)) (.double 6 10 14 17 14 17 10)) (.double 7 9 16 17 16 17 9))) (by decide +kernel)

private theorem sector0placement0baaababaabaabab_excluded : Excluded (pack [161] [266] [98, 266] [273] [84, 140, 161, 273] [84, 273]) :=
  verify_sound (cert := .double 5 12 15 17 15 17 12) (by decide +kernel)

private theorem sector0placement0baaababaabaaba_excluded : Excluded (pack [161] [266] [98, 266] [273] [84, 140, 161, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 4 sector0placement0baaababaabaabaa_excluded sector0placement0baaababaabaabab_excluded

private theorem sector0placement0baaababaabaabb_excluded : Excluded (pack [161] [266] [98, 266] [273] [98, 266] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 8 15 17 15 17 8) (by decide +kernel)

private theorem sector0placement0baaababaabaab_excluded : Excluded (pack [161] [266] [98, 266] [273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 1 sector0placement0baaababaabaaba_excluded sector0placement0baaababaabaabb_excluded

private theorem sector0placement0baaababaabaa_excluded : Excluded (pack [161] [266] [98, 140, 266] [273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 1 sector0placement0baaababaabaaa_excluded sector0placement0baaababaabaab_excluded

private theorem sector0placement0baaababaabab_excluded : Excluded (pack [161] [266] [84] [273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 2 (.split 5 1 (.split 4 3 (.split 4 7 (.split 5 5 (.split 5 6 (.split 4 0 (.split 5 0 (.double 5 9 11 12 16 8 16) (.double 5 9 15 12 16 8 12)) (.split 5 0 (.double 5 11 14 8 16 8 12) (.double 8 11 14 17 14 17 11))) (.double 7 13 14 17 14 17 13)) (.double 5 12 16 17 16 17 12)) (.double 6 10 15 17 15 17 10)) (.double 7 9 14 17 14 17 9)) (.double 6 11 15 17 15 17 11)) (.double 5 8 16 17 16 17 8)) (by decide +kernel)

private theorem sector0placement0baaababaaba_excluded : Excluded (pack [161] [266] [84, 98, 140, 266] [273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 4 sector0placement0baaababaabaa_excluded sector0placement0baaababaabab_excluded

private theorem sector0placement0baaababaabbaa_excluded : Excluded (pack [161] [266] [161, 273] [273] [84, 98, 140, 266] [84, 98, 161, 273]) :=
  verify_sound (cert := .split 2 4 (.split 4 4 (.split 4 8 (.split 5 2 (.split 5 7 (.split 4 1 (.split 5 0 (.double 5 9 16 12 14 8 12) (.double 5 9 11 12 14 8 14)) (.split 5 0 (.double 8 11 15 17 15 17 11) (.double 5 11 15 8 14 8 12))) (.double 7 13 15 17 15 17 13)) (.double 6 11 16 17 16 17 11)) (.double 6 10 16 17 16 17 10)) (.double 7 9 15 17 15 17 9)) (.split 4 5 (.split 4 7 (.split 5 1 (.split 5 8 (.split 4 1 (.split 5 0 (.double 8 11 16 17 16 17 11) (.double 5 11 16 8 14 8 12)) (.split 5 0 (.double 5 9 15 12 14 8 12) (.double 5 9 11 12 14 8 14))) (.double 7 13 16 17 16 17 13)) (.double 6 11 15 17 15 17 11)) (.double 6 10 15 17 15 17 10)) (.double 7 9 16 17 16 17 9))) (by decide +kernel)

private theorem sector0placement0baaababaabbab_excluded : Excluded (pack [161] [266] [161, 273] [273] [84, 98, 140, 266] [140, 266]) :=
  verify_sound (cert := .double 5 12 14 17 14 17 12) (by decide +kernel)

private theorem sector0placement0baaababaabba_excluded : Excluded (pack [161] [266] [161, 273] [273] [84, 98, 140, 266] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 3 sector0placement0baaababaabbaa_excluded sector0placement0baaababaabbab_excluded

private theorem sector0placement0baaababaabbb_excluded : Excluded (pack [161] [266] [161, 273] [273] [161, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 8 14 17 14 17 8) (by decide +kernel)

private theorem sector0placement0baaababaabb_excluded : Excluded (pack [161] [266] [161, 273] [273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 0 sector0placement0baaababaabba_excluded sector0placement0baaababaabbb_excluded

private theorem sector0placement0baaababaab_excluded : Excluded (pack [161] [266] [84, 98, 140, 161, 266, 273] [273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector0placement0baaababaaba_excluded sector0placement0baaababaabb_excluded

private theorem sector0placement0baaababaa_excluded : Excluded (pack [161] [266] [84, 98, 140, 161, 266, 273] [140, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 0 sector0placement0baaababaaa_excluded sector0placement0baaababaab_excluded

private theorem sector0placement0baaababab_excluded : Excluded (pack [161] [266] [84, 98, 140, 161, 266, 273] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 6 10 11 17 11 17 10) (by decide +kernel)

private theorem sector0placement0baaababa_excluded : Excluded (pack [161] [266] [84, 98, 140, 161, 266, 273] [84, 140, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 6 sector0placement0baaababaa_excluded sector0placement0baaababab_excluded

private theorem sector0placement0baaababb_excluded : Excluded (pack [161] [266] [84, 98, 140, 161, 266, 273] [161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 7 9 13 17 13 17 9) (by decide +kernel)

private theorem sector0placement0baaabab_excluded : Excluded (pack [161] [266] [84, 98, 140, 161, 266, 273] [84, 140, 161, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 5 sector0placement0baaababa_excluded sector0placement0baaababb_excluded

private theorem sector0placement0baaaba_excluded : Excluded (pack [161] [98, 266] [84, 98, 140, 161, 266, 273] [84, 140, 161, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 1 3 sector0placement0baaabaa_excluded sector0placement0baaabab_excluded

private theorem sector0placement0baaabb_excluded : Excluded (pack [161] [98, 266] [84, 98, 140, 161, 266, 273] [98, 266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 8 12 17 12 17 8) (by decide +kernel)

private theorem sector0placement0baaab_excluded : Excluded (pack [161] [98, 266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 1 sector0placement0baaaba_excluded sector0placement0baaabb_excluded

private theorem sector0placement0baaa_excluded : Excluded (pack [161] [98, 140, 266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 1 1 sector0placement0baaaa_excluded sector0placement0baaab_excluded

private theorem sector0placement0baabaaaaaaa_excluded : Excluded (pack [161] [84] [140] [98] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 2 (.split 5 1 (.split 4 4 (.split 4 6 (.split 5 3 (.split 5 8 (.split 4 0 (.split 5 0 (.double 8 12 15 17 15 17 12) (.double 5 12 15 8 16 8 13)) (.split 5 0 (.double 5 9 14 13 16 8 13) (.double 5 9 12 13 16 8 16))) (.double 5 13 16 17 16 17 13)) (.double 6 12 14 17 14 17 12)) (.double 6 10 14 17 14 17 10)) (.double 7 9 15 17 15 17 9)) (.double 7 11 15 17 15 17 11)) (.double 5 8 16 17 16 17 8)) (by decide +kernel)

private theorem sector0placement0baabaaaaaabaa_excluded : Excluded (pack [161] [84] [98, 266] [98] [84, 140, 161, 273] [84, 98, 266, 273]) :=
  verify_sound (cert := .split 2 3 (.split 4 3 (.split 4 8 (.split 5 0 (.split 5 5 (.split 4 0 (.split 5 1 (.double 5 9 12 13 15 8 15) (.double 5 9 16 13 15 8 13)) (.split 5 1 (.double 5 12 14 8 15 8 13) (.double 8 12 14 17 14 17 12))) (.double 6 12 16 17 16 17 12)) (.double 7 11 14 17 14 17 11)) (.double 6 10 16 17 16 17 10)) (.double 7 9 14 17 14 17 9)) (.split 4 5 (.split 4 6 (.split 5 2 (.split 5 3 (.split 4 0 (.split 5 0 (.double 8 12 16 17 16 17 12) (.double 5 12 16 8 15 8 13)) (.split 5 0 (.double 5 9 14 13 15 8 13) (.double 5 9 12 13 15 8 15))) (.double 6 12 14 17 14 17 12)) (.double 7 11 16 17 16 17 11)) (.double 6 10 14 17 14 17 10)) (.double 7 9 16 17 16 17 9))) (by decide +kernel)

private theorem sector0placement0baabaaaaaabab_excluded : Excluded (pack [161] [84] [98, 266] [98] [84, 140, 161, 273] [140, 161]) :=
  verify_sound (cert := .double 5 13 15 17 15 17 13) (by decide +kernel)

private theorem sector0placement0baabaaaaaaba_excluded : Excluded (pack [161] [84] [98, 266] [98] [84, 140, 161, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 7 sector0placement0baabaaaaaabaa_excluded sector0placement0baabaaaaaabab_excluded

private theorem sector0placement0baabaaaaaabb_excluded : Excluded (pack [161] [84] [98, 266] [98] [98, 266] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 8 15 17 15 17 8) (by decide +kernel)

private theorem sector0placement0baabaaaaaab_excluded : Excluded (pack [161] [84] [98, 266] [98] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 1 sector0placement0baabaaaaaaba_excluded sector0placement0baabaaaaaabb_excluded

private theorem sector0placement0baabaaaaaa_excluded : Excluded (pack [161] [84] [98, 140, 266] [98] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 1 sector0placement0baabaaaaaaa_excluded sector0placement0baabaaaaaab_excluded

private theorem sector0placement0baabaaaaab_excluded : Excluded (pack [161] [84] [84] [98] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 2 (.split 5 0 (.split 4 3 (.split 4 7 (.split 5 4 (.split 5 8 (.split 4 0 (.split 5 1 (.double 5 9 15 13 16 8 13) (.double 5 9 12 13 16 8 16)) (.split 5 1 (.double 8 12 14 17 14 17 12) (.double 5 12 14 8 16 8 13))) (.double 5 13 16 17 16 17 13)) (.double 6 12 15 17 15 17 12)) (.double 6 10 15 17 15 17 10)) (.double 7 9 14 17 14 17 9)) (.double 7 11 14 17 14 17 11)) (.double 5 8 16 17 16 17 8)) (by decide +kernel)

private theorem sector0placement0baabaaaaa_excluded : Excluded (pack [161] [84] [84, 98, 140, 266] [98] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 4 sector0placement0baabaaaaaa_excluded sector0placement0baabaaaaab_excluded

private theorem sector0placement0baabaaaabaa_excluded : Excluded (pack [161] [84] [161, 273] [98] [84, 98, 140, 266] [140, 161, 266, 273]) :=
  verify_sound (cert := .split 2 4 (.split 4 4 (.split 4 8 (.split 5 1 (.split 5 5 (.split 4 1 (.split 5 0 (.double 5 9 12 13 14 8 14) (.double 5 9 16 13 14 8 13)) (.split 5 0 (.double 5 12 15 8 14 8 13) (.double 8 12 15 17 15 17 12))) (.double 6 12 16 17 16 17 12)) (.double 7 11 15 17 15 17 11)) (.double 6 10 16 17 16 17 10)) (.double 7 9 15 17 15 17 9)) (.split 4 5 (.split 4 7 (.split 5 2 (.split 5 4 (.split 4 1 (.split 5 0 (.double 5 12 16 8 14 8 13) (.double 8 12 16 17 16 17 12)) (.split 5 0 (.double 5 9 12 13 14 8 14) (.double 5 9 15 13 14 8 13))) (.double 6 12 15 17 15 17 12)) (.double 7 11 16 17 16 17 11)) (.double 6 10 15 17 15 17 10)) (.double 7 9 16 17 16 17 9))) (by decide +kernel)

private theorem sector0placement0baabaaaabab_excluded : Excluded (pack [161] [84] [161, 273] [98] [84, 98, 140, 266] [84, 98]) :=
  verify_sound (cert := .double 5 13 14 17 14 17 13) (by decide +kernel)

private theorem sector0placement0baabaaaaba_excluded : Excluded (pack [161] [84] [161, 273] [98] [84, 98, 140, 266] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 6 sector0placement0baabaaaabaa_excluded sector0placement0baabaaaabab_excluded

private theorem sector0placement0baabaaaabb_excluded : Excluded (pack [161] [84] [161, 273] [98] [161, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 8 14 17 14 17 8) (by decide +kernel)

private theorem sector0placement0baabaaaab_excluded : Excluded (pack [161] [84] [161, 273] [98] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 0 sector0placement0baabaaaaba_excluded sector0placement0baabaaaabb_excluded

private theorem sector0placement0baabaaaa_excluded : Excluded (pack [161] [84] [84, 98, 140, 161, 266, 273] [98] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector0placement0baabaaaaa_excluded sector0placement0baabaaaab_excluded

private theorem sector0placement0baabaaabaaa_excluded : Excluded (pack [161] [84] [140] [273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 2 (.split 5 1 (.split 4 4 (.split 4 6 (.split 5 3 (.split 5 8 (.split 4 0 (.split 5 0 (.double 5 10 11 13 16 8 16) (.double 5 10 15 13 16 8 13)) (.split 5 0 (.double 5 11 14 8 16 8 13) (.double 8 11 14 17 14 17 11))) (.double 5 13 16 17 16 17 13)) (.double 6 12 14 17 14 17 12)) (.double 6 10 14 17 14 17 10)) (.double 7 9 15 17 15 17 9)) (.double 7 11 15 17 15 17 11)) (.double 5 8 16 17 16 17 8)) (by decide +kernel)

private theorem sector0placement0baabaaabaabaa_excluded : Excluded (pack [161] [84] [98, 266] [273] [84, 140, 161, 273] [84, 98, 266, 273]) :=
  verify_sound (cert := .split 2 3 (.split 4 3 (.split 4 8 (.split 5 0 (.split 5 5 (.split 4 0 (.split 5 1 (.double 8 11 16 17 16 17 11) (.double 5 11 16 8 15 8 13)) (.split 5 1 (.double 5 10 14 13 15 8 13) (.double 5 10 11 13 15 8 15))) (.double 6 12 16 17 16 17 12)) (.double 7 11 14 17 14 17 11)) (.double 6 10 16 17 16 17 10)) (.double 7 9 14 17 14 17 9)) (.split 4 5 (.split 4 6 (.split 5 2 (.split 5 3 (.split 4 0 (.split 5 0 (.double 5 10 11 13 15 8 15) (.double 5 10 16 13 15 8 13)) (.split 5 0 (.double 5 11 14 8 15 8 13) (.double 8 11 14 17 14 17 11))) (.double 6 12 14 17 14 17 12)) (.double 7 11 16 17 16 17 11)) (.double 6 10 14 17 14 17 10)) (.double 7 9 16 17 16 17 9))) (by decide +kernel)

private theorem sector0placement0baabaaabaabab_excluded : Excluded (pack [161] [84] [98, 266] [273] [84, 140, 161, 273] [140, 161]) :=
  verify_sound (cert := .double 5 13 15 17 15 17 13) (by decide +kernel)


end DegreeFour
