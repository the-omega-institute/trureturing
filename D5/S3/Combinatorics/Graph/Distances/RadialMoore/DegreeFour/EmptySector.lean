/- GID: D5/S3/Combinatorics/Graph/Distances/RadialMoore/DegreeFour/EmptySector
   generality: I
   mirror-B: none(waiver:covered-by-degree-four-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Distances/RadialMoore/DegreeFourRefutation.result; instance=D5/S3/Combinatorics/Graph/Distances/RadialMoore/DegreeFour/Boundary.every_sector_excluded
   digest: Check short-walk exclusion certificates for the listed block choices. -/

module

import all D5.S3.Combinatorics.Graph.Distances.RadialMoore.DegreeFour.EmptySector5

namespace DegreeFour
set_option maxHeartbeats 0
set_option maxRecDepth 10000

set_option cbv.maxSteps 400000
private theorem sector0placement0bbbaaaaab_excluded : Excluded (pack [273] [161] [161, 273] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 0 sector0placement0bbbaaaaaba_excluded sector0placement0bbbaaaaabb_excluded

private theorem sector0placement0bbbaaaaa_excluded : Excluded (pack [273] [161] [84, 98, 140, 161, 266, 273] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector0placement0bbbaaaaaa_excluded sector0placement0bbbaaaaab_excluded

private theorem sector0placement0bbbaaaabaaa_excluded : Excluded (pack [273] [161] [140] [266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 2 (.split 5 2 (.split 4 3 (.split 4 7 (.split 5 4 (.split 5 6 (.split 4 0 (.split 5 0 (.double 5 9 15 11 16 8 11) (.double 5 9 12 11 16 8 16)) (.split 5 0 (.double 8 12 14 17 14 17 12) (.double 5 12 14 8 16 8 11))) (.double 6 13 14 17 14 17 13)) (.double 7 12 15 17 15 17 12)) (.double 7 10 15 17 15 17 10)) (.double 6 9 14 17 14 17 9)) (.double 5 11 16 17 16 17 11)) (.double 5 8 16 17 16 17 8)) (by decide +kernel)

private theorem sector0placement0bbbaaaabaabaa_excluded : Excluded (pack [273] [161] [98, 266] [266] [84, 140, 161, 273] [84, 140, 161, 273]) :=
  verify_sound (cert := .split 2 3 (.split 4 5 (.split 4 6 (.split 5 3 (.split 5 8 (.split 4 0 (.split 5 0 (.double 5 12 16 8 15 8 11) (.double 8 12 16 17 16 17 12)) (.split 5 0 (.double 5 9 12 11 15 8 15) (.double 5 9 14 11 15 8 11))) (.double 6 13 16 17 16 17 13)) (.double 7 12 14 17 14 17 12)) (.double 7 10 14 17 14 17 10)) (.double 6 9 16 17 16 17 9)) (.split 4 3 (.split 4 8 (.split 5 5 (.split 5 6 (.split 4 0 (.split 5 0 (.double 5 9 16 11 15 8 11) (.double 5 9 12 11 15 8 15)) (.split 5 0 (.double 8 12 14 17 14 17 12) (.double 5 12 14 8 15 8 11))) (.double 6 13 14 17 14 17 13)) (.double 7 12 16 17 16 17 12)) (.double 7 10 16 17 16 17 10)) (.double 6 9 14 17 14 17 9))) (by decide +kernel)

private theorem sector0placement0bbbaaaabaabab_excluded : Excluded (pack [273] [161] [98, 266] [266] [84, 140, 161, 273] [98, 266]) :=
  verify_sound (cert := .double 5 11 15 17 15 17 11) (by decide +kernel)

private theorem sector0placement0bbbaaaabaaba_excluded : Excluded (pack [273] [161] [98, 266] [266] [84, 140, 161, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 1 sector0placement0bbbaaaabaabaa_excluded sector0placement0bbbaaaabaabab_excluded

private theorem sector0placement0bbbaaaabaabb_excluded : Excluded (pack [273] [161] [98, 266] [266] [98, 266] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 8 15 17 15 17 8) (by decide +kernel)

private theorem sector0placement0bbbaaaabaab_excluded : Excluded (pack [273] [161] [98, 266] [266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 1 sector0placement0bbbaaaabaaba_excluded sector0placement0bbbaaaabaabb_excluded

private theorem sector0placement0bbbaaaabaa_excluded : Excluded (pack [273] [161] [98, 140, 266] [266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 1 sector0placement0bbbaaaabaaa_excluded sector0placement0bbbaaaabaab_excluded

private theorem sector0placement0bbbaaaabab_excluded : Excluded (pack [273] [161] [84] [266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 2 (.split 5 2 (.split 4 4 (.split 4 6 (.split 5 3 (.split 5 7 (.split 4 0 (.split 5 0 (.double 5 12 15 8 16 8 11) (.double 8 12 15 17 15 17 12)) (.split 5 0 (.double 5 9 12 11 16 8 16) (.double 5 9 14 11 16 8 11))) (.double 6 13 15 17 15 17 13)) (.double 7 12 14 17 14 17 12)) (.double 7 10 14 17 14 17 10)) (.double 6 9 15 17 15 17 9)) (.double 5 11 16 17 16 17 11)) (.double 5 8 16 17 16 17 8)) (by decide +kernel)

private theorem sector0placement0bbbaaaaba_excluded : Excluded (pack [273] [161] [84, 98, 140, 266] [266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 4 sector0placement0bbbaaaabaa_excluded sector0placement0bbbaaaabab_excluded

private theorem sector0placement0bbbaaaabbaa_excluded : Excluded (pack [273] [161] [161, 273] [266] [84, 98, 140, 266] [84, 98, 140, 266]) :=
  verify_sound (cert := .split 2 4 (.split 4 5 (.split 4 7 (.split 5 4 (.split 5 8 (.split 4 1 (.split 5 1 (.double 5 12 16 8 14 8 11) (.double 8 12 16 17 16 17 12)) (.split 5 1 (.double 5 9 12 11 14 8 14) (.double 5 9 15 11 14 8 11))) (.double 6 13 16 17 16 17 13)) (.double 7 12 15 17 15 17 12)) (.double 7 10 15 17 15 17 10)) (.double 6 9 16 17 16 17 9)) (.split 4 4 (.split 4 8 (.split 5 5 (.split 5 7 (.split 4 1 (.split 5 1 (.double 5 9 16 11 14 8 11) (.double 5 9 12 11 14 8 14)) (.split 5 1 (.double 8 12 15 17 15 17 12) (.double 5 12 15 8 14 8 11))) (.double 6 13 15 17 15 17 13)) (.double 7 12 16 17 16 17 12)) (.double 7 10 16 17 16 17 10)) (.double 6 9 15 17 15 17 9))) (by decide +kernel)

private theorem sector0placement0bbbaaaabbab_excluded : Excluded (pack [273] [161] [161, 273] [266] [84, 98, 140, 266] [161, 273]) :=
  verify_sound (cert := .double 5 11 14 17 14 17 11) (by decide +kernel)

private theorem sector0placement0bbbaaaabba_excluded : Excluded (pack [273] [161] [161, 273] [266] [84, 98, 140, 266] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 0 sector0placement0bbbaaaabbaa_excluded sector0placement0bbbaaaabbab_excluded

private theorem sector0placement0bbbaaaabbb_excluded : Excluded (pack [273] [161] [161, 273] [266] [161, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 8 14 17 14 17 8) (by decide +kernel)

private theorem sector0placement0bbbaaaabb_excluded : Excluded (pack [273] [161] [161, 273] [266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 0 sector0placement0bbbaaaabba_excluded sector0placement0bbbaaaabbb_excluded

private theorem sector0placement0bbbaaaab_excluded : Excluded (pack [273] [161] [84, 98, 140, 161, 266, 273] [266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector0placement0bbbaaaaba_excluded sector0placement0bbbaaaabb_excluded

private theorem sector0placement0bbbaaaa_excluded : Excluded (pack [273] [161] [84, 98, 140, 161, 266, 273] [84, 266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 1 sector0placement0bbbaaaaa_excluded sector0placement0bbbaaaab_excluded

private theorem sector0placement0bbbaaab_excluded : Excluded (pack [273] [161] [84, 98, 140, 161, 266, 273] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 7 10 12 17 12 17 10) (by decide +kernel)

private theorem sector0placement0bbbaaa_excluded : Excluded (pack [273] [161] [84, 98, 140, 161, 266, 273] [84, 140, 266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 7 sector0placement0bbbaaaa_excluded sector0placement0bbbaaab_excluded

private theorem sector0placement0bbbaab_excluded : Excluded (pack [273] [161] [84, 98, 140, 161, 266, 273] [98] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 6 9 13 17 13 17 9) (by decide +kernel)

private theorem sector0placement0bbbaa_excluded : Excluded (pack [273] [161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 5 sector0placement0bbbaaa_excluded sector0placement0bbbaab_excluded

private theorem sector0placement0bbbabaaaaaa_excluded : Excluded (pack [273] [273] [140] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 2 (.split 5 2 (.split 4 3 (.split 4 7 (.split 5 3 (.split 5 7 (.split 4 0 (.split 5 0 (.double 5 9 15 11 16 8 11) (.double 5 9 13 11 16 8 16)) (.split 5 0 (.double 8 13 14 17 14 17 13) (.double 5 13 14 8 16 8 11))) (.double 7 13 15 17 15 17 13)) (.double 6 12 14 17 14 17 12)) (.double 7 10 15 17 15 17 10)) (.double 6 9 14 17 14 17 9)) (.double 5 11 16 17 16 17 11)) (.double 5 8 16 17 16 17 8)) (by decide +kernel)

private theorem sector0placement0bbbabaaaaabaa_excluded : Excluded (pack [273] [273] [98, 266] [140] [84, 140, 161, 273] [84, 140, 161, 273]) :=
  verify_sound (cert := .split 2 3 (.split 4 5 (.split 4 6 (.split 5 5 (.split 5 6 (.split 4 0 (.split 5 0 (.double 5 13 16 8 15 8 11) (.double 8 13 16 17 16 17 13)) (.split 5 0 (.double 5 9 13 11 15 8 15) (.double 5 9 14 11 15 8 11))) (.double 7 13 14 17 14 17 13)) (.double 6 12 16 17 16 17 12)) (.double 7 10 14 17 14 17 10)) (.double 6 9 16 17 16 17 9)) (.split 4 3 (.split 4 8 (.split 5 3 (.split 5 8 (.split 4 0 (.split 5 0 (.double 5 9 16 11 15 8 11) (.double 5 9 13 11 15 8 15)) (.split 5 0 (.double 8 13 14 17 14 17 13) (.double 5 13 14 8 15 8 11))) (.double 7 13 16 17 16 17 13)) (.double 6 12 14 17 14 17 12)) (.double 7 10 16 17 16 17 10)) (.double 6 9 14 17 14 17 9))) (by decide +kernel)

private theorem sector0placement0bbbabaaaaabab_excluded : Excluded (pack [273] [273] [98, 266] [140] [84, 140, 161, 273] [98, 266]) :=
  verify_sound (cert := .double 5 11 15 17 15 17 11) (by decide +kernel)

private theorem sector0placement0bbbabaaaaaba_excluded : Excluded (pack [273] [273] [98, 266] [140] [84, 140, 161, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 1 sector0placement0bbbabaaaaabaa_excluded sector0placement0bbbabaaaaabab_excluded

private theorem sector0placement0bbbabaaaaabb_excluded : Excluded (pack [273] [273] [98, 266] [140] [98, 266] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 8 15 17 15 17 8) (by decide +kernel)

private theorem sector0placement0bbbabaaaaab_excluded : Excluded (pack [273] [273] [98, 266] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 1 sector0placement0bbbabaaaaaba_excluded sector0placement0bbbabaaaaabb_excluded

private theorem sector0placement0bbbabaaaaa_excluded : Excluded (pack [273] [273] [98, 140, 266] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 1 sector0placement0bbbabaaaaaa_excluded sector0placement0bbbabaaaaab_excluded

private theorem sector0placement0bbbabaaaab_excluded : Excluded (pack [273] [273] [84] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 2 (.split 5 2 (.split 4 4 (.split 4 6 (.split 5 4 (.split 5 6 (.split 4 0 (.split 5 0 (.double 5 13 15 8 16 8 11) (.double 8 13 15 17 15 17 13)) (.split 5 0 (.double 5 9 13 11 16 8 16) (.double 5 9 14 11 16 8 11))) (.double 7 13 14 17 14 17 13)) (.double 6 12 15 17 15 17 12)) (.double 7 10 14 17 14 17 10)) (.double 6 9 15 17 15 17 9)) (.double 5 11 16 17 16 17 11)) (.double 5 8 16 17 16 17 8)) (by decide +kernel)

private theorem sector0placement0bbbabaaaa_excluded : Excluded (pack [273] [273] [84, 98, 140, 266] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 4 sector0placement0bbbabaaaaa_excluded sector0placement0bbbabaaaab_excluded

private theorem sector0placement0bbbabaaabaa_excluded : Excluded (pack [273] [273] [161, 273] [140] [84, 98, 140, 266] [84, 98, 140, 266]) :=
  verify_sound (cert := .split 2 4 (.split 4 5 (.split 4 7 (.split 5 5 (.split 5 7 (.split 4 1 (.split 5 1 (.double 5 13 16 8 14 8 11) (.double 8 13 16 17 16 17 13)) (.split 5 1 (.double 5 9 13 11 14 8 14) (.double 5 9 15 11 14 8 11))) (.double 7 13 15 17 15 17 13)) (.double 6 12 16 17 16 17 12)) (.double 7 10 15 17 15 17 10)) (.double 6 9 16 17 16 17 9)) (.split 4 4 (.split 4 8 (.split 5 4 (.split 5 8 (.split 4 1 (.split 5 1 (.double 5 9 16 11 14 8 11) (.double 5 9 13 11 14 8 14)) (.split 5 1 (.double 8 13 15 17 15 17 13) (.double 5 13 15 8 14 8 11))) (.double 7 13 16 17 16 17 13)) (.double 6 12 15 17 15 17 12)) (.double 7 10 16 17 16 17 10)) (.double 6 9 15 17 15 17 9))) (by decide +kernel)

private theorem sector0placement0bbbabaaabab_excluded : Excluded (pack [273] [273] [161, 273] [140] [84, 98, 140, 266] [161, 273]) :=
  verify_sound (cert := .double 5 11 14 17 14 17 11) (by decide +kernel)

private theorem sector0placement0bbbabaaaba_excluded : Excluded (pack [273] [273] [161, 273] [140] [84, 98, 140, 266] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 0 sector0placement0bbbabaaabaa_excluded sector0placement0bbbabaaabab_excluded

private theorem sector0placement0bbbabaaabb_excluded : Excluded (pack [273] [273] [161, 273] [140] [161, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 8 14 17 14 17 8) (by decide +kernel)

private theorem sector0placement0bbbabaaab_excluded : Excluded (pack [273] [273] [161, 273] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 0 sector0placement0bbbabaaaba_excluded sector0placement0bbbabaaabb_excluded

private theorem sector0placement0bbbabaaa_excluded : Excluded (pack [273] [273] [84, 98, 140, 161, 266, 273] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector0placement0bbbabaaaa_excluded sector0placement0bbbabaaab_excluded

private theorem sector0placement0bbbabaabaaa_excluded : Excluded (pack [273] [273] [140] [98] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 2 (.split 5 2 (.split 4 3 (.split 4 7 (.split 5 3 (.split 5 7 (.split 4 0 (.split 5 0 (.double 5 12 15 8 16 8 11) (.double 8 12 15 17 15 17 12)) (.split 5 0 (.double 5 10 12 11 16 8 16) (.double 5 10 14 11 16 8 11))) (.double 7 13 15 17 15 17 13)) (.double 6 12 14 17 14 17 12)) (.double 7 10 15 17 15 17 10)) (.double 6 9 14 17 14 17 9)) (.double 5 11 16 17 16 17 11)) (.double 5 8 16 17 16 17 8)) (by decide +kernel)

private theorem sector0placement0bbbabaabaabaa_excluded : Excluded (pack [273] [273] [98, 266] [98] [84, 140, 161, 273] [84, 140, 161, 273]) :=
  verify_sound (cert := .split 2 3 (.split 4 5 (.split 4 6 (.split 5 5 (.split 5 6 (.split 4 0 (.split 5 0 (.double 5 10 16 11 15 8 11) (.double 5 10 12 11 15 8 15)) (.split 5 0 (.double 8 12 14 17 14 17 12) (.double 5 12 14 8 15 8 11))) (.double 7 13 14 17 14 17 13)) (.double 6 12 16 17 16 17 12)) (.double 7 10 14 17 14 17 10)) (.double 6 9 16 17 16 17 9)) (.split 4 3 (.split 4 8 (.split 5 3 (.split 5 8 (.split 4 0 (.split 5 0 (.double 5 12 16 8 15 8 11) (.double 8 12 16 17 16 17 12)) (.split 5 0 (.double 5 10 12 11 15 8 15) (.double 5 10 14 11 15 8 11))) (.double 7 13 16 17 16 17 13)) (.double 6 12 14 17 14 17 12)) (.double 7 10 16 17 16 17 10)) (.double 6 9 14 17 14 17 9))) (by decide +kernel)

private theorem sector0placement0bbbabaabaabab_excluded : Excluded (pack [273] [273] [98, 266] [98] [84, 140, 161, 273] [98, 266]) :=
  verify_sound (cert := .double 5 11 15 17 15 17 11) (by decide +kernel)

private theorem sector0placement0bbbabaabaaba_excluded : Excluded (pack [273] [273] [98, 266] [98] [84, 140, 161, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 1 sector0placement0bbbabaabaabaa_excluded sector0placement0bbbabaabaabab_excluded

private theorem sector0placement0bbbabaabaabb_excluded : Excluded (pack [273] [273] [98, 266] [98] [98, 266] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 8 15 17 15 17 8) (by decide +kernel)

private theorem sector0placement0bbbabaabaab_excluded : Excluded (pack [273] [273] [98, 266] [98] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 1 sector0placement0bbbabaabaaba_excluded sector0placement0bbbabaabaabb_excluded

private theorem sector0placement0bbbabaabaa_excluded : Excluded (pack [273] [273] [98, 140, 266] [98] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 1 sector0placement0bbbabaabaaa_excluded sector0placement0bbbabaabaab_excluded

private theorem sector0placement0bbbabaabab_excluded : Excluded (pack [273] [273] [84] [98] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 2 (.split 5 2 (.split 4 4 (.split 4 6 (.split 5 4 (.split 5 6 (.split 4 0 (.split 5 0 (.double 5 10 15 11 16 8 11) (.double 5 10 12 11 16 8 16)) (.split 5 0 (.double 8 12 14 17 14 17 12) (.double 5 12 14 8 16 8 11))) (.double 7 13 14 17 14 17 13)) (.double 6 12 15 17 15 17 12)) (.double 7 10 14 17 14 17 10)) (.double 6 9 15 17 15 17 9)) (.double 5 11 16 17 16 17 11)) (.double 5 8 16 17 16 17 8)) (by decide +kernel)

private theorem sector0placement0bbbabaaba_excluded : Excluded (pack [273] [273] [84, 98, 140, 266] [98] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 4 sector0placement0bbbabaabaa_excluded sector0placement0bbbabaabab_excluded

private theorem sector0placement0bbbabaabbaa_excluded : Excluded (pack [273] [273] [161, 273] [98] [84, 98, 140, 266] [84, 98, 140, 266]) :=
  verify_sound (cert := .split 2 4 (.split 4 5 (.split 4 7 (.split 5 5 (.split 5 7 (.split 4 1 (.split 5 1 (.double 5 10 16 11 14 8 11) (.double 5 10 12 11 14 8 14)) (.split 5 1 (.double 8 12 15 17 15 17 12) (.double 5 12 15 8 14 8 11))) (.double 7 13 15 17 15 17 13)) (.double 6 12 16 17 16 17 12)) (.double 7 10 15 17 15 17 10)) (.double 6 9 16 17 16 17 9)) (.split 4 4 (.split 4 8 (.split 5 4 (.split 5 8 (.split 4 1 (.split 5 1 (.double 5 12 16 8 14 8 11) (.double 8 12 16 17 16 17 12)) (.split 5 1 (.double 5 10 12 11 14 8 14) (.double 5 10 15 11 14 8 11))) (.double 7 13 16 17 16 17 13)) (.double 6 12 15 17 15 17 12)) (.double 7 10 16 17 16 17 10)) (.double 6 9 15 17 15 17 9))) (by decide +kernel)

private theorem sector0placement0bbbabaabbab_excluded : Excluded (pack [273] [273] [161, 273] [98] [84, 98, 140, 266] [161, 273]) :=
  verify_sound (cert := .double 5 11 14 17 14 17 11) (by decide +kernel)

private theorem sector0placement0bbbabaabba_excluded : Excluded (pack [273] [273] [161, 273] [98] [84, 98, 140, 266] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 0 sector0placement0bbbabaabbaa_excluded sector0placement0bbbabaabbab_excluded

private theorem sector0placement0bbbabaabbb_excluded : Excluded (pack [273] [273] [161, 273] [98] [161, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 8 14 17 14 17 8) (by decide +kernel)

private theorem sector0placement0bbbabaabb_excluded : Excluded (pack [273] [273] [161, 273] [98] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 0 sector0placement0bbbabaabba_excluded sector0placement0bbbabaabbb_excluded

private theorem sector0placement0bbbabaab_excluded : Excluded (pack [273] [273] [84, 98, 140, 161, 266, 273] [98] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector0placement0bbbabaaba_excluded sector0placement0bbbabaabb_excluded

private theorem sector0placement0bbbabaa_excluded : Excluded (pack [273] [273] [84, 98, 140, 161, 266, 273] [98, 140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 1 sector0placement0bbbabaaa_excluded sector0placement0bbbabaab_excluded

private theorem sector0placement0bbbabab_excluded : Excluded (pack [273] [273] [84, 98, 140, 161, 266, 273] [266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 7 10 13 17 13 17 10) (by decide +kernel)

private theorem sector0placement0bbbaba_excluded : Excluded (pack [273] [273] [84, 98, 140, 161, 266, 273] [98, 140, 266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 8 sector0placement0bbbabaa_excluded sector0placement0bbbabab_excluded

private theorem sector0placement0bbbabb_excluded : Excluded (pack [273] [273] [84, 98, 140, 161, 266, 273] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 6 9 12 17 12 17 9) (by decide +kernel)

private theorem sector0placement0bbbab_excluded : Excluded (pack [273] [273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 4 sector0placement0bbbaba_excluded sector0placement0bbbabb_excluded

private theorem sector0placement0bbba_excluded : Excluded (pack [273] [161, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 1 4 sector0placement0bbbaa_excluded sector0placement0bbbab_excluded

private theorem sector0placement0bbbb_excluded : Excluded (pack [273] [161, 273] [84, 98, 140, 161, 266, 273] [161, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 8 11 17 11 17 8) (by decide +kernel)

private theorem sector0placement0bbb_excluded : Excluded (pack [273] [161, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 0 sector0placement0bbba_excluded sector0placement0bbbb_excluded

private theorem sector0placement0bb_excluded : Excluded (pack [273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 1 0 sector0placement0bba_excluded sector0placement0bbb_excluded

private theorem sector0placement0b_excluded : Excluded (pack [161, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 0 4 sector0placement0ba_excluded sector0placement0bb_excluded

private theorem sector0placement0_excluded : Excluded (pack [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 0 0 sector0placement0a_excluded sector0placement0b_excluded

private theorem sector0placement0_result : Excluded (placementChoices sector0placement0) := by
  have hc : placementChoices sector0placement0 = (pack [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) := by
    funext k
    fin_cases k <;> cbv
  rw [hc]
  exact sector0placement0_excluded

theorem sector0_excluded {p : List PlacedArc} (hp : p ∈ place (sector 0)) :
    Excluded (placementChoices p) := by
  have enum : place (sector 0) = [sector0placement0] := by decide +kernel
  rw [enum] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact sector0placement0_result

end DegreeFour
