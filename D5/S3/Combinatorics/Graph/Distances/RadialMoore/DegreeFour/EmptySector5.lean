/- GID: D5/S3/Combinatorics/Graph/Distances/RadialMoore/DegreeFour/EmptySector5
   generality: I
   mirror-B: none(waiver:covered-by-degree-four-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Distances/RadialMoore/DegreeFourRefutation.result; instance=D5/S3/Combinatorics/Graph/Distances/RadialMoore/DegreeFour/Boundary.every_sector_excluded
   digest: Check short-walk exclusion certificates for the listed block choices. -/

module

import all D5.S3.Combinatorics.Graph.Distances.RadialMoore.DegreeFour.EmptySector4

namespace DegreeFour
set_option maxHeartbeats 0
set_option maxRecDepth 10000

set_option cbv.maxSteps 400000
private theorem sector0placement0baabaaabaaba_excluded : Excluded (pack [161] [84] [98, 266] [273] [84, 140, 161, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 7 sector0placement0baabaaabaabaa_excluded sector0placement0baabaaabaabab_excluded

private theorem sector0placement0baabaaabaabb_excluded : Excluded (pack [161] [84] [98, 266] [273] [98, 266] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 8 15 17 15 17 8) (by decide +kernel)

private theorem sector0placement0baabaaabaab_excluded : Excluded (pack [161] [84] [98, 266] [273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 1 sector0placement0baabaaabaaba_excluded sector0placement0baabaaabaabb_excluded

private theorem sector0placement0baabaaabaa_excluded : Excluded (pack [161] [84] [98, 140, 266] [273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 1 sector0placement0baabaaabaaa_excluded sector0placement0baabaaabaab_excluded

private theorem sector0placement0baabaaabab_excluded : Excluded (pack [161] [84] [84] [273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 2 (.split 5 0 (.split 4 3 (.split 4 7 (.split 5 4 (.split 5 8 (.split 4 0 (.split 5 1 (.double 5 11 15 8 16 8 13) (.double 8 11 15 17 15 17 11)) (.split 5 1 (.double 5 10 11 13 16 8 16) (.double 5 10 14 13 16 8 13))) (.double 5 13 16 17 16 17 13)) (.double 6 12 15 17 15 17 12)) (.double 6 10 15 17 15 17 10)) (.double 7 9 14 17 14 17 9)) (.double 7 11 14 17 14 17 11)) (.double 5 8 16 17 16 17 8)) (by decide +kernel)

private theorem sector0placement0baabaaaba_excluded : Excluded (pack [161] [84] [84, 98, 140, 266] [273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 4 sector0placement0baabaaabaa_excluded sector0placement0baabaaabab_excluded

private theorem sector0placement0baabaaabbaa_excluded : Excluded (pack [161] [84] [161, 273] [273] [84, 98, 140, 266] [140, 161, 266, 273]) :=
  verify_sound (cert := .split 2 4 (.split 4 4 (.split 4 8 (.split 5 1 (.split 5 5 (.split 4 1 (.split 5 0 (.double 8 11 16 17 16 17 11) (.double 5 11 16 8 14 8 13)) (.split 5 0 (.double 5 10 15 13 14 8 13) (.double 5 10 11 13 14 8 14))) (.double 6 12 16 17 16 17 12)) (.double 7 11 15 17 15 17 11)) (.double 6 10 16 17 16 17 10)) (.double 7 9 15 17 15 17 9)) (.split 4 5 (.split 4 7 (.split 5 2 (.split 5 4 (.split 4 1 (.split 5 0 (.double 5 10 16 13 14 8 13) (.double 5 10 11 13 14 8 14)) (.split 5 0 (.double 8 11 15 17 15 17 11) (.double 5 11 15 8 14 8 13))) (.double 6 12 15 17 15 17 12)) (.double 7 11 16 17 16 17 11)) (.double 6 10 15 17 15 17 10)) (.double 7 9 16 17 16 17 9))) (by decide +kernel)

private theorem sector0placement0baabaaabbab_excluded : Excluded (pack [161] [84] [161, 273] [273] [84, 98, 140, 266] [84, 98]) :=
  verify_sound (cert := .double 5 13 14 17 14 17 13) (by decide +kernel)

private theorem sector0placement0baabaaabba_excluded : Excluded (pack [161] [84] [161, 273] [273] [84, 98, 140, 266] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 6 sector0placement0baabaaabbaa_excluded sector0placement0baabaaabbab_excluded

private theorem sector0placement0baabaaabbb_excluded : Excluded (pack [161] [84] [161, 273] [273] [161, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 8 14 17 14 17 8) (by decide +kernel)

private theorem sector0placement0baabaaabb_excluded : Excluded (pack [161] [84] [161, 273] [273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 0 sector0placement0baabaaabba_excluded sector0placement0baabaaabbb_excluded

private theorem sector0placement0baabaaab_excluded : Excluded (pack [161] [84] [84, 98, 140, 161, 266, 273] [273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector0placement0baabaaaba_excluded sector0placement0baabaaabb_excluded

private theorem sector0placement0baabaaa_excluded : Excluded (pack [161] [84] [84, 98, 140, 161, 266, 273] [98, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 0 sector0placement0baabaaaa_excluded sector0placement0baabaaab_excluded

private theorem sector0placement0baabaab_excluded : Excluded (pack [161] [84] [84, 98, 140, 161, 266, 273] [161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 6 10 12 17 12 17 10) (by decide +kernel)

private theorem sector0placement0baabaa_excluded : Excluded (pack [161] [84] [84, 98, 140, 161, 266, 273] [98, 161, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 7 sector0placement0baabaaa_excluded sector0placement0baabaab_excluded

private theorem sector0placement0baabab_excluded : Excluded (pack [161] [84] [84, 98, 140, 161, 266, 273] [266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 7 9 11 17 11 17 9) (by decide +kernel)

private theorem sector0placement0baaba_excluded : Excluded (pack [161] [84] [84, 98, 140, 161, 266, 273] [98, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 3 sector0placement0baabaa_excluded sector0placement0baabab_excluded

private theorem sector0placement0baabb_excluded : Excluded (pack [161] [84] [84, 98, 140, 161, 266, 273] [84, 140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 8 13 17 13 17 8) (by decide +kernel)

private theorem sector0placement0baab_excluded : Excluded (pack [161] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 2 sector0placement0baaba_excluded sector0placement0baabb_excluded

private theorem sector0placement0baa_excluded : Excluded (pack [161] [84, 98, 140, 266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 1 4 sector0placement0baaa_excluded sector0placement0baab_excluded

private theorem sector0placement0babaaaaaaaa_excluded : Excluded (pack [161] [161] [140] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 2 (.split 5 2 (.split 4 4 (.split 4 6 (.split 5 4 (.split 5 6 (.split 4 0 (.split 5 0 (.double 5 13 15 8 16 8 11) (.double 8 13 15 17 15 17 13)) (.split 5 0 (.double 5 9 13 11 16 8 16) (.double 5 9 14 11 16 8 11))) (.double 6 13 14 17 14 17 13)) (.double 7 12 15 17 15 17 12)) (.double 6 10 14 17 14 17 10)) (.double 7 9 15 17 15 17 9)) (.double 5 11 16 17 16 17 11)) (.double 5 8 16 17 16 17 8)) (by decide +kernel)

private theorem sector0placement0babaaaaaaabaa_excluded : Excluded (pack [161] [161] [98, 266] [140] [84, 140, 161, 273] [84, 140, 161, 273]) :=
  verify_sound (cert := .split 2 3 (.split 4 3 (.split 4 8 (.split 5 3 (.split 5 8 (.split 4 0 (.split 5 0 (.double 5 9 16 11 15 8 11) (.double 5 9 13 11 15 8 15)) (.split 5 0 (.double 8 13 14 17 14 17 13) (.double 5 13 14 8 15 8 11))) (.double 6 13 16 17 16 17 13)) (.double 7 12 14 17 14 17 12)) (.double 6 10 16 17 16 17 10)) (.double 7 9 14 17 14 17 9)) (.split 4 5 (.split 4 6 (.split 5 5 (.split 5 6 (.split 4 0 (.split 5 0 (.double 5 13 16 8 15 8 11) (.double 8 13 16 17 16 17 13)) (.split 5 0 (.double 5 9 13 11 15 8 15) (.double 5 9 14 11 15 8 11))) (.double 6 13 14 17 14 17 13)) (.double 7 12 16 17 16 17 12)) (.double 6 10 14 17 14 17 10)) (.double 7 9 16 17 16 17 9))) (by decide +kernel)

private theorem sector0placement0babaaaaaaabab_excluded : Excluded (pack [161] [161] [98, 266] [140] [84, 140, 161, 273] [98, 266]) :=
  verify_sound (cert := .double 5 11 15 17 15 17 11) (by decide +kernel)

private theorem sector0placement0babaaaaaaaba_excluded : Excluded (pack [161] [161] [98, 266] [140] [84, 140, 161, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 1 sector0placement0babaaaaaaabaa_excluded sector0placement0babaaaaaaabab_excluded

private theorem sector0placement0babaaaaaaabb_excluded : Excluded (pack [161] [161] [98, 266] [140] [98, 266] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 8 15 17 15 17 8) (by decide +kernel)

private theorem sector0placement0babaaaaaaab_excluded : Excluded (pack [161] [161] [98, 266] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 1 sector0placement0babaaaaaaaba_excluded sector0placement0babaaaaaaabb_excluded

private theorem sector0placement0babaaaaaaa_excluded : Excluded (pack [161] [161] [98, 140, 266] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 1 sector0placement0babaaaaaaaa_excluded sector0placement0babaaaaaaab_excluded

private theorem sector0placement0babaaaaaab_excluded : Excluded (pack [161] [161] [84] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 2 (.split 5 2 (.split 4 3 (.split 4 7 (.split 5 3 (.split 5 7 (.split 4 0 (.split 5 0 (.double 5 9 15 11 16 8 11) (.double 5 9 13 11 16 8 16)) (.split 5 0 (.double 8 13 14 17 14 17 13) (.double 5 13 14 8 16 8 11))) (.double 6 13 15 17 15 17 13)) (.double 7 12 14 17 14 17 12)) (.double 6 10 15 17 15 17 10)) (.double 7 9 14 17 14 17 9)) (.double 5 11 16 17 16 17 11)) (.double 5 8 16 17 16 17 8)) (by decide +kernel)

private theorem sector0placement0babaaaaaa_excluded : Excluded (pack [161] [161] [84, 98, 140, 266] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 4 sector0placement0babaaaaaaa_excluded sector0placement0babaaaaaab_excluded

private theorem sector0placement0babaaaaabaa_excluded : Excluded (pack [161] [161] [161, 273] [140] [84, 98, 140, 266] [84, 98, 140, 266]) :=
  verify_sound (cert := .split 2 4 (.split 4 4 (.split 4 8 (.split 5 4 (.split 5 8 (.split 4 1 (.split 5 1 (.double 5 9 16 11 14 8 11) (.double 5 9 13 11 14 8 14)) (.split 5 1 (.double 8 13 15 17 15 17 13) (.double 5 13 15 8 14 8 11))) (.double 6 13 16 17 16 17 13)) (.double 7 12 15 17 15 17 12)) (.double 6 10 16 17 16 17 10)) (.double 7 9 15 17 15 17 9)) (.split 4 5 (.split 4 7 (.split 5 5 (.split 5 7 (.split 4 1 (.split 5 1 (.double 5 13 16 8 14 8 11) (.double 8 13 16 17 16 17 13)) (.split 5 1 (.double 5 9 13 11 14 8 14) (.double 5 9 15 11 14 8 11))) (.double 6 13 15 17 15 17 13)) (.double 7 12 16 17 16 17 12)) (.double 6 10 15 17 15 17 10)) (.double 7 9 16 17 16 17 9))) (by decide +kernel)

private theorem sector0placement0babaaaaabab_excluded : Excluded (pack [161] [161] [161, 273] [140] [84, 98, 140, 266] [161, 273]) :=
  verify_sound (cert := .double 5 11 14 17 14 17 11) (by decide +kernel)

private theorem sector0placement0babaaaaaba_excluded : Excluded (pack [161] [161] [161, 273] [140] [84, 98, 140, 266] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 0 sector0placement0babaaaaabaa_excluded sector0placement0babaaaaabab_excluded

private theorem sector0placement0babaaaaabb_excluded : Excluded (pack [161] [161] [161, 273] [140] [161, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 8 14 17 14 17 8) (by decide +kernel)

private theorem sector0placement0babaaaaab_excluded : Excluded (pack [161] [161] [161, 273] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 0 sector0placement0babaaaaaba_excluded sector0placement0babaaaaabb_excluded

private theorem sector0placement0babaaaaa_excluded : Excluded (pack [161] [161] [84, 98, 140, 161, 266, 273] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector0placement0babaaaaaa_excluded sector0placement0babaaaaab_excluded

private theorem sector0placement0babaaaabaaa_excluded : Excluded (pack [161] [161] [140] [98] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 2 (.split 5 2 (.split 4 4 (.split 4 6 (.split 5 4 (.split 5 6 (.split 4 0 (.split 5 0 (.double 5 10 15 11 16 8 11) (.double 5 10 12 11 16 8 16)) (.split 5 0 (.double 8 12 14 17 14 17 12) (.double 5 12 14 8 16 8 11))) (.double 6 13 14 17 14 17 13)) (.double 7 12 15 17 15 17 12)) (.double 6 10 14 17 14 17 10)) (.double 7 9 15 17 15 17 9)) (.double 5 11 16 17 16 17 11)) (.double 5 8 16 17 16 17 8)) (by decide +kernel)

private theorem sector0placement0babaaaabaabaa_excluded : Excluded (pack [161] [161] [98, 266] [98] [84, 140, 161, 273] [84, 140, 161, 273]) :=
  verify_sound (cert := .split 2 3 (.split 4 3 (.split 4 8 (.split 5 3 (.split 5 8 (.split 4 0 (.split 5 0 (.double 5 12 16 8 15 8 11) (.double 8 12 16 17 16 17 12)) (.split 5 0 (.double 5 10 12 11 15 8 15) (.double 5 10 14 11 15 8 11))) (.double 6 13 16 17 16 17 13)) (.double 7 12 14 17 14 17 12)) (.double 6 10 16 17 16 17 10)) (.double 7 9 14 17 14 17 9)) (.split 4 5 (.split 4 6 (.split 5 5 (.split 5 6 (.split 4 0 (.split 5 0 (.double 5 10 16 11 15 8 11) (.double 5 10 12 11 15 8 15)) (.split 5 0 (.double 8 12 14 17 14 17 12) (.double 5 12 14 8 15 8 11))) (.double 6 13 14 17 14 17 13)) (.double 7 12 16 17 16 17 12)) (.double 6 10 14 17 14 17 10)) (.double 7 9 16 17 16 17 9))) (by decide +kernel)

private theorem sector0placement0babaaaabaabab_excluded : Excluded (pack [161] [161] [98, 266] [98] [84, 140, 161, 273] [98, 266]) :=
  verify_sound (cert := .double 5 11 15 17 15 17 11) (by decide +kernel)

private theorem sector0placement0babaaaabaaba_excluded : Excluded (pack [161] [161] [98, 266] [98] [84, 140, 161, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 1 sector0placement0babaaaabaabaa_excluded sector0placement0babaaaabaabab_excluded

private theorem sector0placement0babaaaabaabb_excluded : Excluded (pack [161] [161] [98, 266] [98] [98, 266] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 8 15 17 15 17 8) (by decide +kernel)

private theorem sector0placement0babaaaabaab_excluded : Excluded (pack [161] [161] [98, 266] [98] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 1 sector0placement0babaaaabaaba_excluded sector0placement0babaaaabaabb_excluded

private theorem sector0placement0babaaaabaa_excluded : Excluded (pack [161] [161] [98, 140, 266] [98] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 1 sector0placement0babaaaabaaa_excluded sector0placement0babaaaabaab_excluded

private theorem sector0placement0babaaaabab_excluded : Excluded (pack [161] [161] [84] [98] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 2 (.split 5 2 (.split 4 3 (.split 4 7 (.split 5 3 (.split 5 7 (.split 4 0 (.split 5 0 (.double 5 12 15 8 16 8 11) (.double 8 12 15 17 15 17 12)) (.split 5 0 (.double 5 10 12 11 16 8 16) (.double 5 10 14 11 16 8 11))) (.double 6 13 15 17 15 17 13)) (.double 7 12 14 17 14 17 12)) (.double 6 10 15 17 15 17 10)) (.double 7 9 14 17 14 17 9)) (.double 5 11 16 17 16 17 11)) (.double 5 8 16 17 16 17 8)) (by decide +kernel)

private theorem sector0placement0babaaaaba_excluded : Excluded (pack [161] [161] [84, 98, 140, 266] [98] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 4 sector0placement0babaaaabaa_excluded sector0placement0babaaaabab_excluded

private theorem sector0placement0babaaaabbaa_excluded : Excluded (pack [161] [161] [161, 273] [98] [84, 98, 140, 266] [84, 98, 140, 266]) :=
  verify_sound (cert := .split 2 4 (.split 4 4 (.split 4 8 (.split 5 4 (.split 5 8 (.split 4 1 (.split 5 1 (.double 5 12 16 8 14 8 11) (.double 8 12 16 17 16 17 12)) (.split 5 1 (.double 5 10 12 11 14 8 14) (.double 5 10 15 11 14 8 11))) (.double 6 13 16 17 16 17 13)) (.double 7 12 15 17 15 17 12)) (.double 6 10 16 17 16 17 10)) (.double 7 9 15 17 15 17 9)) (.split 4 5 (.split 4 7 (.split 5 5 (.split 5 7 (.split 4 1 (.split 5 1 (.double 5 10 16 11 14 8 11) (.double 5 10 12 11 14 8 14)) (.split 5 1 (.double 8 12 15 17 15 17 12) (.double 5 12 15 8 14 8 11))) (.double 6 13 15 17 15 17 13)) (.double 7 12 16 17 16 17 12)) (.double 6 10 15 17 15 17 10)) (.double 7 9 16 17 16 17 9))) (by decide +kernel)

private theorem sector0placement0babaaaabbab_excluded : Excluded (pack [161] [161] [161, 273] [98] [84, 98, 140, 266] [161, 273]) :=
  verify_sound (cert := .double 5 11 14 17 14 17 11) (by decide +kernel)

private theorem sector0placement0babaaaabba_excluded : Excluded (pack [161] [161] [161, 273] [98] [84, 98, 140, 266] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 0 sector0placement0babaaaabbaa_excluded sector0placement0babaaaabbab_excluded

private theorem sector0placement0babaaaabbb_excluded : Excluded (pack [161] [161] [161, 273] [98] [161, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 8 14 17 14 17 8) (by decide +kernel)

private theorem sector0placement0babaaaabb_excluded : Excluded (pack [161] [161] [161, 273] [98] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 0 sector0placement0babaaaabba_excluded sector0placement0babaaaabbb_excluded

private theorem sector0placement0babaaaab_excluded : Excluded (pack [161] [161] [84, 98, 140, 161, 266, 273] [98] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector0placement0babaaaaba_excluded sector0placement0babaaaabb_excluded

private theorem sector0placement0babaaaa_excluded : Excluded (pack [161] [161] [84, 98, 140, 161, 266, 273] [98, 140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 1 sector0placement0babaaaaa_excluded sector0placement0babaaaab_excluded

private theorem sector0placement0babaaab_excluded : Excluded (pack [161] [161] [84, 98, 140, 161, 266, 273] [266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 6 10 13 17 13 17 10) (by decide +kernel)

private theorem sector0placement0babaaa_excluded : Excluded (pack [161] [161] [84, 98, 140, 161, 266, 273] [98, 140, 266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 8 sector0placement0babaaaa_excluded sector0placement0babaaab_excluded

private theorem sector0placement0babaab_excluded : Excluded (pack [161] [161] [84, 98, 140, 161, 266, 273] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 7 9 12 17 12 17 9) (by decide +kernel)

private theorem sector0placement0babaa_excluded : Excluded (pack [161] [161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 4 sector0placement0babaaa_excluded sector0placement0babaab_excluded

private theorem sector0placement0bababaaaaaa_excluded : Excluded (pack [161] [273] [140] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 2 (.split 5 2 (.split 4 4 (.split 4 6 (.split 5 3 (.split 5 7 (.split 4 0 (.split 5 0 (.double 5 10 15 11 16 8 11) (.double 5 10 13 11 16 8 16)) (.split 5 0 (.double 8 13 14 17 14 17 13) (.double 5 13 14 8 16 8 11))) (.double 7 13 15 17 15 17 13)) (.double 6 12 14 17 14 17 12)) (.double 6 10 14 17 14 17 10)) (.double 7 9 15 17 15 17 9)) (.double 5 11 16 17 16 17 11)) (.double 5 8 16 17 16 17 8)) (by decide +kernel)

private theorem sector0placement0bababaaaaabaa_excluded : Excluded (pack [161] [273] [98, 266] [84] [84, 140, 161, 273] [84, 140, 161, 273]) :=
  verify_sound (cert := .split 2 3 (.split 4 3 (.split 4 8 (.split 5 5 (.split 5 6 (.split 4 0 (.split 5 0 (.double 5 13 16 8 15 8 11) (.double 8 13 16 17 16 17 13)) (.split 5 0 (.double 5 10 13 11 15 8 15) (.double 5 10 14 11 15 8 11))) (.double 7 13 14 17 14 17 13)) (.double 6 12 16 17 16 17 12)) (.double 6 10 16 17 16 17 10)) (.double 7 9 14 17 14 17 9)) (.split 4 5 (.split 4 6 (.split 5 3 (.split 5 8 (.split 4 0 (.split 5 0 (.double 5 10 16 11 15 8 11) (.double 5 10 13 11 15 8 15)) (.split 5 0 (.double 8 13 14 17 14 17 13) (.double 5 13 14 8 15 8 11))) (.double 7 13 16 17 16 17 13)) (.double 6 12 14 17 14 17 12)) (.double 6 10 14 17 14 17 10)) (.double 7 9 16 17 16 17 9))) (by decide +kernel)

private theorem sector0placement0bababaaaaabab_excluded : Excluded (pack [161] [273] [98, 266] [84] [84, 140, 161, 273] [98, 266]) :=
  verify_sound (cert := .double 5 11 15 17 15 17 11) (by decide +kernel)

private theorem sector0placement0bababaaaaaba_excluded : Excluded (pack [161] [273] [98, 266] [84] [84, 140, 161, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 1 sector0placement0bababaaaaabaa_excluded sector0placement0bababaaaaabab_excluded

private theorem sector0placement0bababaaaaabb_excluded : Excluded (pack [161] [273] [98, 266] [84] [98, 266] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 8 15 17 15 17 8) (by decide +kernel)

private theorem sector0placement0bababaaaaab_excluded : Excluded (pack [161] [273] [98, 266] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 1 sector0placement0bababaaaaaba_excluded sector0placement0bababaaaaabb_excluded

private theorem sector0placement0bababaaaaa_excluded : Excluded (pack [161] [273] [98, 140, 266] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 1 sector0placement0bababaaaaaa_excluded sector0placement0bababaaaaab_excluded

private theorem sector0placement0bababaaaab_excluded : Excluded (pack [161] [273] [84] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 2 (.split 5 2 (.split 4 3 (.split 4 7 (.split 5 4 (.split 5 6 (.split 4 0 (.split 5 0 (.double 5 13 15 8 16 8 11) (.double 8 13 15 17 15 17 13)) (.split 5 0 (.double 5 10 13 11 16 8 16) (.double 5 10 14 11 16 8 11))) (.double 7 13 14 17 14 17 13)) (.double 6 12 15 17 15 17 12)) (.double 6 10 15 17 15 17 10)) (.double 7 9 14 17 14 17 9)) (.double 5 11 16 17 16 17 11)) (.double 5 8 16 17 16 17 8)) (by decide +kernel)

private theorem sector0placement0bababaaaa_excluded : Excluded (pack [161] [273] [84, 98, 140, 266] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 4 sector0placement0bababaaaaa_excluded sector0placement0bababaaaab_excluded

private theorem sector0placement0bababaaabaa_excluded : Excluded (pack [161] [273] [161, 273] [84] [84, 98, 140, 266] [84, 98, 140, 266]) :=
  verify_sound (cert := .split 2 4 (.split 4 4 (.split 4 8 (.split 5 5 (.split 5 7 (.split 4 1 (.split 5 1 (.double 5 13 16 8 14 8 11) (.double 8 13 16 17 16 17 13)) (.split 5 1 (.double 5 10 13 11 14 8 14) (.double 5 10 15 11 14 8 11))) (.double 7 13 15 17 15 17 13)) (.double 6 12 16 17 16 17 12)) (.double 6 10 16 17 16 17 10)) (.double 7 9 15 17 15 17 9)) (.split 4 5 (.split 4 7 (.split 5 4 (.split 5 8 (.split 4 1 (.split 5 1 (.double 5 10 16 11 14 8 11) (.double 5 10 13 11 14 8 14)) (.split 5 1 (.double 8 13 15 17 15 17 13) (.double 5 13 15 8 14 8 11))) (.double 7 13 16 17 16 17 13)) (.double 6 12 15 17 15 17 12)) (.double 6 10 15 17 15 17 10)) (.double 7 9 16 17 16 17 9))) (by decide +kernel)

private theorem sector0placement0bababaaabab_excluded : Excluded (pack [161] [273] [161, 273] [84] [84, 98, 140, 266] [161, 273]) :=
  verify_sound (cert := .double 5 11 14 17 14 17 11) (by decide +kernel)

private theorem sector0placement0bababaaaba_excluded : Excluded (pack [161] [273] [161, 273] [84] [84, 98, 140, 266] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 0 sector0placement0bababaaabaa_excluded sector0placement0bababaaabab_excluded

private theorem sector0placement0bababaaabb_excluded : Excluded (pack [161] [273] [161, 273] [84] [161, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 8 14 17 14 17 8) (by decide +kernel)

private theorem sector0placement0bababaaab_excluded : Excluded (pack [161] [273] [161, 273] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 0 sector0placement0bababaaaba_excluded sector0placement0bababaaabb_excluded

private theorem sector0placement0bababaaa_excluded : Excluded (pack [161] [273] [84, 98, 140, 161, 266, 273] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector0placement0bababaaaa_excluded sector0placement0bababaaab_excluded

private theorem sector0placement0bababaabaaa_excluded : Excluded (pack [161] [273] [140] [266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 2 (.split 5 2 (.split 4 4 (.split 4 6 (.split 5 3 (.split 5 7 (.split 4 0 (.split 5 0 (.double 5 12 15 8 16 8 11) (.double 8 12 15 17 15 17 12)) (.split 5 0 (.double 5 9 12 11 16 8 16) (.double 5 9 14 11 16 8 11))) (.double 7 13 15 17 15 17 13)) (.double 6 12 14 17 14 17 12)) (.double 6 10 14 17 14 17 10)) (.double 7 9 15 17 15 17 9)) (.double 5 11 16 17 16 17 11)) (.double 5 8 16 17 16 17 8)) (by decide +kernel)

private theorem sector0placement0bababaabaabaa_excluded : Excluded (pack [161] [273] [98, 266] [266] [84, 140, 161, 273] [84, 140, 161, 273]) :=
  verify_sound (cert := .split 2 3 (.split 4 3 (.split 4 8 (.split 5 5 (.split 5 6 (.split 4 0 (.split 5 0 (.double 5 9 16 11 15 8 11) (.double 5 9 12 11 15 8 15)) (.split 5 0 (.double 8 12 14 17 14 17 12) (.double 5 12 14 8 15 8 11))) (.double 7 13 14 17 14 17 13)) (.double 6 12 16 17 16 17 12)) (.double 6 10 16 17 16 17 10)) (.double 7 9 14 17 14 17 9)) (.split 4 5 (.split 4 6 (.split 5 3 (.split 5 8 (.split 4 0 (.split 5 0 (.double 5 12 16 8 15 8 11) (.double 8 12 16 17 16 17 12)) (.split 5 0 (.double 5 9 12 11 15 8 15) (.double 5 9 14 11 15 8 11))) (.double 7 13 16 17 16 17 13)) (.double 6 12 14 17 14 17 12)) (.double 6 10 14 17 14 17 10)) (.double 7 9 16 17 16 17 9))) (by decide +kernel)

private theorem sector0placement0bababaabaabab_excluded : Excluded (pack [161] [273] [98, 266] [266] [84, 140, 161, 273] [98, 266]) :=
  verify_sound (cert := .double 5 11 15 17 15 17 11) (by decide +kernel)

private theorem sector0placement0bababaabaaba_excluded : Excluded (pack [161] [273] [98, 266] [266] [84, 140, 161, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 1 sector0placement0bababaabaabaa_excluded sector0placement0bababaabaabab_excluded

private theorem sector0placement0bababaabaabb_excluded : Excluded (pack [161] [273] [98, 266] [266] [98, 266] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 8 15 17 15 17 8) (by decide +kernel)

private theorem sector0placement0bababaabaab_excluded : Excluded (pack [161] [273] [98, 266] [266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 1 sector0placement0bababaabaaba_excluded sector0placement0bababaabaabb_excluded

private theorem sector0placement0bababaabaa_excluded : Excluded (pack [161] [273] [98, 140, 266] [266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 1 sector0placement0bababaabaaa_excluded sector0placement0bababaabaab_excluded

private theorem sector0placement0bababaabab_excluded : Excluded (pack [161] [273] [84] [266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 2 (.split 5 2 (.split 4 3 (.split 4 7 (.split 5 4 (.split 5 6 (.split 4 0 (.split 5 0 (.double 5 9 15 11 16 8 11) (.double 5 9 12 11 16 8 16)) (.split 5 0 (.double 8 12 14 17 14 17 12) (.double 5 12 14 8 16 8 11))) (.double 7 13 14 17 14 17 13)) (.double 6 12 15 17 15 17 12)) (.double 6 10 15 17 15 17 10)) (.double 7 9 14 17 14 17 9)) (.double 5 11 16 17 16 17 11)) (.double 5 8 16 17 16 17 8)) (by decide +kernel)

private theorem sector0placement0bababaaba_excluded : Excluded (pack [161] [273] [84, 98, 140, 266] [266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 4 sector0placement0bababaabaa_excluded sector0placement0bababaabab_excluded

private theorem sector0placement0bababaabbaa_excluded : Excluded (pack [161] [273] [161, 273] [266] [84, 98, 140, 266] [84, 98, 140, 266]) :=
  verify_sound (cert := .split 2 4 (.split 4 4 (.split 4 8 (.split 5 5 (.split 5 7 (.split 4 1 (.split 5 1 (.double 5 9 16 11 14 8 11) (.double 5 9 12 11 14 8 14)) (.split 5 1 (.double 8 12 15 17 15 17 12) (.double 5 12 15 8 14 8 11))) (.double 7 13 15 17 15 17 13)) (.double 6 12 16 17 16 17 12)) (.double 6 10 16 17 16 17 10)) (.double 7 9 15 17 15 17 9)) (.split 4 5 (.split 4 7 (.split 5 4 (.split 5 8 (.split 4 1 (.split 5 1 (.double 5 12 16 8 14 8 11) (.double 8 12 16 17 16 17 12)) (.split 5 1 (.double 5 9 12 11 14 8 14) (.double 5 9 15 11 14 8 11))) (.double 7 13 16 17 16 17 13)) (.double 6 12 15 17 15 17 12)) (.double 6 10 15 17 15 17 10)) (.double 7 9 16 17 16 17 9))) (by decide +kernel)

private theorem sector0placement0bababaabbab_excluded : Excluded (pack [161] [273] [161, 273] [266] [84, 98, 140, 266] [161, 273]) :=
  verify_sound (cert := .double 5 11 14 17 14 17 11) (by decide +kernel)

private theorem sector0placement0bababaabba_excluded : Excluded (pack [161] [273] [161, 273] [266] [84, 98, 140, 266] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 0 sector0placement0bababaabbaa_excluded sector0placement0bababaabbab_excluded

private theorem sector0placement0bababaabbb_excluded : Excluded (pack [161] [273] [161, 273] [266] [161, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 8 14 17 14 17 8) (by decide +kernel)

private theorem sector0placement0bababaabb_excluded : Excluded (pack [161] [273] [161, 273] [266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 0 sector0placement0bababaabba_excluded sector0placement0bababaabbb_excluded

private theorem sector0placement0bababaab_excluded : Excluded (pack [161] [273] [84, 98, 140, 161, 266, 273] [266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector0placement0bababaaba_excluded sector0placement0bababaabb_excluded

private theorem sector0placement0bababaa_excluded : Excluded (pack [161] [273] [84, 98, 140, 161, 266, 273] [84, 266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 1 sector0placement0bababaaa_excluded sector0placement0bababaab_excluded

private theorem sector0placement0bababab_excluded : Excluded (pack [161] [273] [84, 98, 140, 161, 266, 273] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 6 10 12 17 12 17 10) (by decide +kernel)

private theorem sector0placement0bababa_excluded : Excluded (pack [161] [273] [84, 98, 140, 161, 266, 273] [84, 140, 266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 7 sector0placement0bababaa_excluded sector0placement0bababab_excluded

private theorem sector0placement0bababb_excluded : Excluded (pack [161] [273] [84, 98, 140, 161, 266, 273] [98] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 7 9 13 17 13 17 9) (by decide +kernel)

private theorem sector0placement0babab_excluded : Excluded (pack [161] [273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 5 sector0placement0bababa_excluded sector0placement0bababb_excluded

private theorem sector0placement0baba_excluded : Excluded (pack [161] [161, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 1 4 sector0placement0babaa_excluded sector0placement0babab_excluded

private theorem sector0placement0babb_excluded : Excluded (pack [161] [161, 273] [84, 98, 140, 161, 266, 273] [161, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 8 11 17 11 17 8) (by decide +kernel)

private theorem sector0placement0bab_excluded : Excluded (pack [161] [161, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 0 sector0placement0baba_excluded sector0placement0babb_excluded

private theorem sector0placement0ba_excluded : Excluded (pack [161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 1 0 sector0placement0baa_excluded sector0placement0bab_excluded

private theorem sector0placement0bbaaaaaaaaaa_excluded : Excluded (pack [273] [140] [140] [98] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 2 (.split 5 0 (.split 4 3 (.split 4 7 (.split 5 4 (.split 5 8 (.split 4 0 (.split 5 1 (.double 5 9 15 13 16 8 13) (.double 5 9 12 13 16 8 16)) (.split 5 1 (.double 8 12 14 17 14 17 12) (.double 5 12 14 8 16 8 13))) (.double 5 13 16 17 16 17 13)) (.double 7 12 15 17 15 17 12)) (.double 7 10 15 17 15 17 10)) (.double 6 9 14 17 14 17 9)) (.double 6 11 14 17 14 17 11)) (.double 5 8 16 17 16 17 8)) (by decide +kernel)

private theorem sector0placement0bbaaaaaaaaabaa_excluded : Excluded (pack [273] [140] [98, 266] [98] [84, 140, 161, 273] [84, 98, 266, 273]) :=
  verify_sound (cert := .split 2 3 (.split 4 5 (.split 4 6 (.split 5 2 (.split 5 3 (.split 4 0 (.split 5 0 (.double 8 12 16 17 16 17 12) (.double 5 12 16 8 15 8 13)) (.split 5 0 (.double 5 9 14 13 15 8 13) (.double 5 9 12 13 15 8 15))) (.double 7 12 14 17 14 17 12)) (.double 6 11 16 17 16 17 11)) (.double 7 10 14 17 14 17 10)) (.double 6 9 16 17 16 17 9)) (.split 4 3 (.split 4 8 (.split 5 0 (.split 5 5 (.split 4 0 (.split 5 1 (.double 5 9 12 13 15 8 15) (.double 5 9 16 13 15 8 13)) (.split 5 1 (.double 5 12 14 8 15 8 13) (.double 8 12 14 17 14 17 12))) (.double 7 12 16 17 16 17 12)) (.double 6 11 14 17 14 17 11)) (.double 7 10 16 17 16 17 10)) (.double 6 9 14 17 14 17 9))) (by decide +kernel)

private theorem sector0placement0bbaaaaaaaaabab_excluded : Excluded (pack [273] [140] [98, 266] [98] [84, 140, 161, 273] [140, 161]) :=
  verify_sound (cert := .double 5 13 15 17 15 17 13) (by decide +kernel)

private theorem sector0placement0bbaaaaaaaaaba_excluded : Excluded (pack [273] [140] [98, 266] [98] [84, 140, 161, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 7 sector0placement0bbaaaaaaaaabaa_excluded sector0placement0bbaaaaaaaaabab_excluded

private theorem sector0placement0bbaaaaaaaaabb_excluded : Excluded (pack [273] [140] [98, 266] [98] [98, 266] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 8 15 17 15 17 8) (by decide +kernel)

private theorem sector0placement0bbaaaaaaaaab_excluded : Excluded (pack [273] [140] [98, 266] [98] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 1 sector0placement0bbaaaaaaaaaba_excluded sector0placement0bbaaaaaaaaabb_excluded

private theorem sector0placement0bbaaaaaaaaa_excluded : Excluded (pack [273] [140] [98, 140, 266] [98] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 1 sector0placement0bbaaaaaaaaaa_excluded sector0placement0bbaaaaaaaaab_excluded

private theorem sector0placement0bbaaaaaaaab_excluded : Excluded (pack [273] [140] [84] [98] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 2 (.split 5 1 (.split 4 4 (.split 4 6 (.split 5 3 (.split 5 8 (.split 4 0 (.split 5 0 (.double 8 12 15 17 15 17 12) (.double 5 12 15 8 16 8 13)) (.split 5 0 (.double 5 9 14 13 16 8 13) (.double 5 9 12 13 16 8 16))) (.double 5 13 16 17 16 17 13)) (.double 7 12 14 17 14 17 12)) (.double 7 10 14 17 14 17 10)) (.double 6 9 15 17 15 17 9)) (.double 6 11 15 17 15 17 11)) (.double 5 8 16 17 16 17 8)) (by decide +kernel)

private theorem sector0placement0bbaaaaaaaa_excluded : Excluded (pack [273] [140] [84, 98, 140, 266] [98] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 4 sector0placement0bbaaaaaaaaa_excluded sector0placement0bbaaaaaaaab_excluded

private theorem sector0placement0bbaaaaaaabaa_excluded : Excluded (pack [273] [140] [161, 273] [98] [84, 98, 140, 266] [140, 161, 266, 273]) :=
  verify_sound (cert := .split 2 4 (.split 4 5 (.split 4 7 (.split 5 2 (.split 5 4 (.split 4 1 (.split 5 0 (.double 5 12 16 8 14 8 13) (.double 8 12 16 17 16 17 12)) (.split 5 0 (.double 5 9 12 13 14 8 14) (.double 5 9 15 13 14 8 13))) (.double 7 12 15 17 15 17 12)) (.double 6 11 16 17 16 17 11)) (.double 7 10 15 17 15 17 10)) (.double 6 9 16 17 16 17 9)) (.split 4 4 (.split 4 8 (.split 5 1 (.split 5 5 (.split 4 1 (.split 5 0 (.double 5 9 12 13 14 8 14) (.double 5 9 16 13 14 8 13)) (.split 5 0 (.double 5 12 15 8 14 8 13) (.double 8 12 15 17 15 17 12))) (.double 7 12 16 17 16 17 12)) (.double 6 11 15 17 15 17 11)) (.double 7 10 16 17 16 17 10)) (.double 6 9 15 17 15 17 9))) (by decide +kernel)

private theorem sector0placement0bbaaaaaaabab_excluded : Excluded (pack [273] [140] [161, 273] [98] [84, 98, 140, 266] [84, 98]) :=
  verify_sound (cert := .double 5 13 14 17 14 17 13) (by decide +kernel)

private theorem sector0placement0bbaaaaaaaba_excluded : Excluded (pack [273] [140] [161, 273] [98] [84, 98, 140, 266] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 6 sector0placement0bbaaaaaaabaa_excluded sector0placement0bbaaaaaaabab_excluded

private theorem sector0placement0bbaaaaaaabb_excluded : Excluded (pack [273] [140] [161, 273] [98] [161, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 8 14 17 14 17 8) (by decide +kernel)

private theorem sector0placement0bbaaaaaaab_excluded : Excluded (pack [273] [140] [161, 273] [98] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 0 sector0placement0bbaaaaaaaba_excluded sector0placement0bbaaaaaaabb_excluded

private theorem sector0placement0bbaaaaaaa_excluded : Excluded (pack [273] [140] [84, 98, 140, 161, 266, 273] [98] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector0placement0bbaaaaaaaa_excluded sector0placement0bbaaaaaaab_excluded

private theorem sector0placement0bbaaaaaabaaa_excluded : Excluded (pack [273] [140] [140] [273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 2 (.split 5 0 (.split 4 3 (.split 4 7 (.split 5 4 (.split 5 8 (.split 4 0 (.split 5 1 (.double 5 11 15 8 16 8 13) (.double 8 11 15 17 15 17 11)) (.split 5 1 (.double 5 10 11 13 16 8 16) (.double 5 10 14 13 16 8 13))) (.double 5 13 16 17 16 17 13)) (.double 7 12 15 17 15 17 12)) (.double 7 10 15 17 15 17 10)) (.double 6 9 14 17 14 17 9)) (.double 6 11 14 17 14 17 11)) (.double 5 8 16 17 16 17 8)) (by decide +kernel)

private theorem sector0placement0bbaaaaaabaabaa_excluded : Excluded (pack [273] [140] [98, 266] [273] [84, 140, 161, 273] [84, 98, 266, 273]) :=
  verify_sound (cert := .split 2 3 (.split 4 5 (.split 4 6 (.split 5 2 (.split 5 3 (.split 4 0 (.split 5 0 (.double 5 10 11 13 15 8 15) (.double 5 10 16 13 15 8 13)) (.split 5 0 (.double 5 11 14 8 15 8 13) (.double 8 11 14 17 14 17 11))) (.double 7 12 14 17 14 17 12)) (.double 6 11 16 17 16 17 11)) (.double 7 10 14 17 14 17 10)) (.double 6 9 16 17 16 17 9)) (.split 4 3 (.split 4 8 (.split 5 0 (.split 5 5 (.split 4 0 (.split 5 1 (.double 8 11 16 17 16 17 11) (.double 5 11 16 8 15 8 13)) (.split 5 1 (.double 5 10 14 13 15 8 13) (.double 5 10 11 13 15 8 15))) (.double 7 12 16 17 16 17 12)) (.double 6 11 14 17 14 17 11)) (.double 7 10 16 17 16 17 10)) (.double 6 9 14 17 14 17 9))) (by decide +kernel)

private theorem sector0placement0bbaaaaaabaabab_excluded : Excluded (pack [273] [140] [98, 266] [273] [84, 140, 161, 273] [140, 161]) :=
  verify_sound (cert := .double 5 13 15 17 15 17 13) (by decide +kernel)

private theorem sector0placement0bbaaaaaabaaba_excluded : Excluded (pack [273] [140] [98, 266] [273] [84, 140, 161, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 7 sector0placement0bbaaaaaabaabaa_excluded sector0placement0bbaaaaaabaabab_excluded

private theorem sector0placement0bbaaaaaabaabb_excluded : Excluded (pack [273] [140] [98, 266] [273] [98, 266] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 8 15 17 15 17 8) (by decide +kernel)

private theorem sector0placement0bbaaaaaabaab_excluded : Excluded (pack [273] [140] [98, 266] [273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 1 sector0placement0bbaaaaaabaaba_excluded sector0placement0bbaaaaaabaabb_excluded

private theorem sector0placement0bbaaaaaabaa_excluded : Excluded (pack [273] [140] [98, 140, 266] [273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 1 sector0placement0bbaaaaaabaaa_excluded sector0placement0bbaaaaaabaab_excluded

private theorem sector0placement0bbaaaaaabab_excluded : Excluded (pack [273] [140] [84] [273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 2 (.split 5 1 (.split 4 4 (.split 4 6 (.split 5 3 (.split 5 8 (.split 4 0 (.split 5 0 (.double 5 10 11 13 16 8 16) (.double 5 10 15 13 16 8 13)) (.split 5 0 (.double 5 11 14 8 16 8 13) (.double 8 11 14 17 14 17 11))) (.double 5 13 16 17 16 17 13)) (.double 7 12 14 17 14 17 12)) (.double 7 10 14 17 14 17 10)) (.double 6 9 15 17 15 17 9)) (.double 6 11 15 17 15 17 11)) (.double 5 8 16 17 16 17 8)) (by decide +kernel)

private theorem sector0placement0bbaaaaaaba_excluded : Excluded (pack [273] [140] [84, 98, 140, 266] [273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 4 sector0placement0bbaaaaaabaa_excluded sector0placement0bbaaaaaabab_excluded

private theorem sector0placement0bbaaaaaabbaa_excluded : Excluded (pack [273] [140] [161, 273] [273] [84, 98, 140, 266] [140, 161, 266, 273]) :=
  verify_sound (cert := .split 2 4 (.split 4 5 (.split 4 7 (.split 5 2 (.split 5 4 (.split 4 1 (.split 5 0 (.double 5 10 16 13 14 8 13) (.double 5 10 11 13 14 8 14)) (.split 5 0 (.double 8 11 15 17 15 17 11) (.double 5 11 15 8 14 8 13))) (.double 7 12 15 17 15 17 12)) (.double 6 11 16 17 16 17 11)) (.double 7 10 15 17 15 17 10)) (.double 6 9 16 17 16 17 9)) (.split 4 4 (.split 4 8 (.split 5 1 (.split 5 5 (.split 4 1 (.split 5 0 (.double 8 11 16 17 16 17 11) (.double 5 11 16 8 14 8 13)) (.split 5 0 (.double 5 10 15 13 14 8 13) (.double 5 10 11 13 14 8 14))) (.double 7 12 16 17 16 17 12)) (.double 6 11 15 17 15 17 11)) (.double 7 10 16 17 16 17 10)) (.double 6 9 15 17 15 17 9))) (by decide +kernel)

private theorem sector0placement0bbaaaaaabbab_excluded : Excluded (pack [273] [140] [161, 273] [273] [84, 98, 140, 266] [84, 98]) :=
  verify_sound (cert := .double 5 13 14 17 14 17 13) (by decide +kernel)

private theorem sector0placement0bbaaaaaabba_excluded : Excluded (pack [273] [140] [161, 273] [273] [84, 98, 140, 266] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 6 sector0placement0bbaaaaaabbaa_excluded sector0placement0bbaaaaaabbab_excluded

private theorem sector0placement0bbaaaaaabbb_excluded : Excluded (pack [273] [140] [161, 273] [273] [161, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 8 14 17 14 17 8) (by decide +kernel)

private theorem sector0placement0bbaaaaaabb_excluded : Excluded (pack [273] [140] [161, 273] [273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 0 sector0placement0bbaaaaaabba_excluded sector0placement0bbaaaaaabbb_excluded

private theorem sector0placement0bbaaaaaab_excluded : Excluded (pack [273] [140] [84, 98, 140, 161, 266, 273] [273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector0placement0bbaaaaaaba_excluded sector0placement0bbaaaaaabb_excluded

private theorem sector0placement0bbaaaaaa_excluded : Excluded (pack [273] [140] [84, 98, 140, 161, 266, 273] [98, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 0 sector0placement0bbaaaaaaa_excluded sector0placement0bbaaaaaab_excluded

private theorem sector0placement0bbaaaaab_excluded : Excluded (pack [273] [140] [84, 98, 140, 161, 266, 273] [161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 7 10 12 17 12 17 10) (by decide +kernel)

private theorem sector0placement0bbaaaaa_excluded : Excluded (pack [273] [140] [84, 98, 140, 161, 266, 273] [98, 161, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 7 sector0placement0bbaaaaaa_excluded sector0placement0bbaaaaab_excluded

private theorem sector0placement0bbaaaab_excluded : Excluded (pack [273] [140] [84, 98, 140, 161, 266, 273] [266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 6 9 11 17 11 17 9) (by decide +kernel)

private theorem sector0placement0bbaaaa_excluded : Excluded (pack [273] [140] [84, 98, 140, 161, 266, 273] [98, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 3 sector0placement0bbaaaaa_excluded sector0placement0bbaaaab_excluded

private theorem sector0placement0bbaaab_excluded : Excluded (pack [273] [140] [84, 98, 140, 161, 266, 273] [84, 140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 8 13 17 13 17 8) (by decide +kernel)

private theorem sector0placement0bbaaa_excluded : Excluded (pack [273] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 2 sector0placement0bbaaaa_excluded sector0placement0bbaaab_excluded

private theorem sector0placement0bbaabaaaaaaaa_excluded : Excluded (pack [273] [98] [140] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 2 (.split 5 1 (.split 4 3 (.split 4 7 (.split 5 5 (.split 5 6 (.split 4 0 (.split 5 0 (.double 8 13 15 17 15 17 13) (.double 5 13 15 8 16 8 12)) (.split 5 0 (.double 5 10 14 12 16 8 12) (.double 5 10 13 12 16 8 16))) (.double 6 13 14 17 14 17 13)) (.double 5 12 16 17 16 17 12)) (.double 7 10 15 17 15 17 10)) (.double 6 9 14 17 14 17 9)) (.double 7 11 15 17 15 17 11)) (.double 5 8 16 17 16 17 8)) (by decide +kernel)

private theorem sector0placement0bbaabaaaaaaabaa_excluded : Excluded (pack [273] [98] [98, 266] [140] [84, 140, 161, 273] [98, 140, 161, 266]) :=
  verify_sound (cert := .split 2 3 (.split 4 5 (.split 4 6 (.split 5 0 (.split 5 8 (.split 4 0 (.split 5 1 (.double 5 10 13 12 15 8 15) (.double 5 10 16 12 15 8 12)) (.split 5 1 (.double 5 13 14 8 15 8 12) (.double 8 13 14 17 14 17 13))) (.double 6 13 16 17 16 17 13)) (.double 7 11 14 17 14 17 11)) (.double 7 10 14 17 14 17 10)) (.double 6 9 16 17 16 17 9)) (.split 4 3 (.split 4 8 (.split 5 2 (.split 5 6 (.split 4 0 (.split 5 0 (.double 8 13 16 17 16 17 13) (.double 5 13 16 8 15 8 12)) (.split 5 0 (.double 5 10 14 12 15 8 12) (.double 5 10 13 12 15 8 15))) (.double 6 13 14 17 14 17 13)) (.double 7 11 16 17 16 17 11)) (.double 7 10 16 17 16 17 10)) (.double 6 9 14 17 14 17 9))) (by decide +kernel)

private theorem sector0placement0bbaabaaaaaaabab_excluded : Excluded (pack [273] [98] [98, 266] [140] [84, 140, 161, 273] [84, 273]) :=
  verify_sound (cert := .double 5 12 15 17 15 17 12) (by decide +kernel)

private theorem sector0placement0bbaabaaaaaaaba_excluded : Excluded (pack [273] [98] [98, 266] [140] [84, 140, 161, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 4 sector0placement0bbaabaaaaaaabaa_excluded sector0placement0bbaabaaaaaaabab_excluded

private theorem sector0placement0bbaabaaaaaaabb_excluded : Excluded (pack [273] [98] [98, 266] [140] [98, 266] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 8 15 17 15 17 8) (by decide +kernel)

private theorem sector0placement0bbaabaaaaaaab_excluded : Excluded (pack [273] [98] [98, 266] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 1 sector0placement0bbaabaaaaaaaba_excluded sector0placement0bbaabaaaaaaabb_excluded

private theorem sector0placement0bbaabaaaaaaa_excluded : Excluded (pack [273] [98] [98, 140, 266] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 1 sector0placement0bbaabaaaaaaaa_excluded sector0placement0bbaabaaaaaaab_excluded

private theorem sector0placement0bbaabaaaaaab_excluded : Excluded (pack [273] [98] [84] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 2 (.split 5 0 (.split 4 4 (.split 4 6 (.split 5 5 (.split 5 7 (.split 4 0 (.split 5 1 (.double 5 10 15 12 16 8 12) (.double 5 10 13 12 16 8 16)) (.split 5 1 (.double 8 13 14 17 14 17 13) (.double 5 13 14 8 16 8 12))) (.double 6 13 15 17 15 17 13)) (.double 5 12 16 17 16 17 12)) (.double 7 10 14 17 14 17 10)) (.double 6 9 15 17 15 17 9)) (.double 7 11 14 17 14 17 11)) (.double 5 8 16 17 16 17 8)) (by decide +kernel)

private theorem sector0placement0bbaabaaaaaa_excluded : Excluded (pack [273] [98] [84, 98, 140, 266] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 4 sector0placement0bbaabaaaaaaa_excluded sector0placement0bbaabaaaaaab_excluded

private theorem sector0placement0bbaabaaaaabaa_excluded : Excluded (pack [273] [98] [161, 273] [140] [84, 98, 140, 266] [84, 98, 161, 273]) :=
  verify_sound (cert := .split 2 4 (.split 4 5 (.split 4 7 (.split 5 1 (.split 5 8 (.split 4 1 (.split 5 0 (.double 5 10 13 12 14 8 14) (.double 5 10 16 12 14 8 12)) (.split 5 0 (.double 5 13 15 8 14 8 12) (.double 8 13 15 17 15 17 13))) (.double 6 13 16 17 16 17 13)) (.double 7 11 15 17 15 17 11)) (.double 7 10 15 17 15 17 10)) (.double 6 9 16 17 16 17 9)) (.split 4 4 (.split 4 8 (.split 5 2 (.split 5 7 (.split 4 1 (.split 5 0 (.double 5 13 16 8 14 8 12) (.double 8 13 16 17 16 17 13)) (.split 5 0 (.double 5 10 13 12 14 8 14) (.double 5 10 15 12 14 8 12))) (.double 6 13 15 17 15 17 13)) (.double 7 11 16 17 16 17 11)) (.double 7 10 16 17 16 17 10)) (.double 6 9 15 17 15 17 9))) (by decide +kernel)

private theorem sector0placement0bbaabaaaaabab_excluded : Excluded (pack [273] [98] [161, 273] [140] [84, 98, 140, 266] [140, 266]) :=
  verify_sound (cert := .double 5 12 14 17 14 17 12) (by decide +kernel)

private theorem sector0placement0bbaabaaaaaba_excluded : Excluded (pack [273] [98] [161, 273] [140] [84, 98, 140, 266] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 3 sector0placement0bbaabaaaaabaa_excluded sector0placement0bbaabaaaaabab_excluded

private theorem sector0placement0bbaabaaaaabb_excluded : Excluded (pack [273] [98] [161, 273] [140] [161, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 8 14 17 14 17 8) (by decide +kernel)

private theorem sector0placement0bbaabaaaaab_excluded : Excluded (pack [273] [98] [161, 273] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 0 sector0placement0bbaabaaaaaba_excluded sector0placement0bbaabaaaaabb_excluded

private theorem sector0placement0bbaabaaaaa_excluded : Excluded (pack [273] [98] [84, 98, 140, 161, 266, 273] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector0placement0bbaabaaaaaa_excluded sector0placement0bbaabaaaaab_excluded

private theorem sector0placement0bbaabaaaabaaa_excluded : Excluded (pack [273] [98] [140] [273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 2 (.split 5 1 (.split 4 3 (.split 4 7 (.split 5 5 (.split 5 6 (.split 4 0 (.split 5 0 (.double 5 9 11 12 16 8 16) (.double 5 9 15 12 16 8 12)) (.split 5 0 (.double 5 11 14 8 16 8 12) (.double 8 11 14 17 14 17 11))) (.double 6 13 14 17 14 17 13)) (.double 5 12 16 17 16 17 12)) (.double 7 10 15 17 15 17 10)) (.double 6 9 14 17 14 17 9)) (.double 7 11 15 17 15 17 11)) (.double 5 8 16 17 16 17 8)) (by decide +kernel)

private theorem sector0placement0bbaabaaaabaabaa_excluded : Excluded (pack [273] [98] [98, 266] [273] [84, 140, 161, 273] [98, 140, 161, 266]) :=
  verify_sound (cert := .split 2 3 (.split 4 5 (.split 4 6 (.split 5 0 (.split 5 8 (.split 4 0 (.split 5 1 (.double 8 11 16 17 16 17 11) (.double 5 11 16 8 15 8 12)) (.split 5 1 (.double 5 9 14 12 15 8 12) (.double 5 9 11 12 15 8 15))) (.double 6 13 16 17 16 17 13)) (.double 7 11 14 17 14 17 11)) (.double 7 10 14 17 14 17 10)) (.double 6 9 16 17 16 17 9)) (.split 4 3 (.split 4 8 (.split 5 2 (.split 5 6 (.split 4 0 (.split 5 0 (.double 5 9 11 12 15 8 15) (.double 5 9 16 12 15 8 12)) (.split 5 0 (.double 5 11 14 8 15 8 12) (.double 8 11 14 17 14 17 11))) (.double 6 13 14 17 14 17 13)) (.double 7 11 16 17 16 17 11)) (.double 7 10 16 17 16 17 10)) (.double 6 9 14 17 14 17 9))) (by decide +kernel)

private theorem sector0placement0bbaabaaaabaabab_excluded : Excluded (pack [273] [98] [98, 266] [273] [84, 140, 161, 273] [84, 273]) :=
  verify_sound (cert := .double 5 12 15 17 15 17 12) (by decide +kernel)

private theorem sector0placement0bbaabaaaabaaba_excluded : Excluded (pack [273] [98] [98, 266] [273] [84, 140, 161, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 4 sector0placement0bbaabaaaabaabaa_excluded sector0placement0bbaabaaaabaabab_excluded

private theorem sector0placement0bbaabaaaabaabb_excluded : Excluded (pack [273] [98] [98, 266] [273] [98, 266] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 8 15 17 15 17 8) (by decide +kernel)

private theorem sector0placement0bbaabaaaabaab_excluded : Excluded (pack [273] [98] [98, 266] [273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 1 sector0placement0bbaabaaaabaaba_excluded sector0placement0bbaabaaaabaabb_excluded

private theorem sector0placement0bbaabaaaabaa_excluded : Excluded (pack [273] [98] [98, 140, 266] [273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 1 sector0placement0bbaabaaaabaaa_excluded sector0placement0bbaabaaaabaab_excluded

private theorem sector0placement0bbaabaaaabab_excluded : Excluded (pack [273] [98] [84] [273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 2 (.split 5 0 (.split 4 4 (.split 4 6 (.split 5 5 (.split 5 7 (.split 4 0 (.split 5 1 (.double 5 11 15 8 16 8 12) (.double 8 11 15 17 15 17 11)) (.split 5 1 (.double 5 9 11 12 16 8 16) (.double 5 9 14 12 16 8 12))) (.double 6 13 15 17 15 17 13)) (.double 5 12 16 17 16 17 12)) (.double 7 10 14 17 14 17 10)) (.double 6 9 15 17 15 17 9)) (.double 7 11 14 17 14 17 11)) (.double 5 8 16 17 16 17 8)) (by decide +kernel)

private theorem sector0placement0bbaabaaaaba_excluded : Excluded (pack [273] [98] [84, 98, 140, 266] [273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 4 sector0placement0bbaabaaaabaa_excluded sector0placement0bbaabaaaabab_excluded

private theorem sector0placement0bbaabaaaabbaa_excluded : Excluded (pack [273] [98] [161, 273] [273] [84, 98, 140, 266] [84, 98, 161, 273]) :=
  verify_sound (cert := .split 2 4 (.split 4 5 (.split 4 7 (.split 5 1 (.split 5 8 (.split 4 1 (.split 5 0 (.double 8 11 16 17 16 17 11) (.double 5 11 16 8 14 8 12)) (.split 5 0 (.double 5 9 15 12 14 8 12) (.double 5 9 11 12 14 8 14))) (.double 6 13 16 17 16 17 13)) (.double 7 11 15 17 15 17 11)) (.double 7 10 15 17 15 17 10)) (.double 6 9 16 17 16 17 9)) (.split 4 4 (.split 4 8 (.split 5 2 (.split 5 7 (.split 4 1 (.split 5 0 (.double 5 9 16 12 14 8 12) (.double 5 9 11 12 14 8 14)) (.split 5 0 (.double 8 11 15 17 15 17 11) (.double 5 11 15 8 14 8 12))) (.double 6 13 15 17 15 17 13)) (.double 7 11 16 17 16 17 11)) (.double 7 10 16 17 16 17 10)) (.double 6 9 15 17 15 17 9))) (by decide +kernel)

private theorem sector0placement0bbaabaaaabbab_excluded : Excluded (pack [273] [98] [161, 273] [273] [84, 98, 140, 266] [140, 266]) :=
  verify_sound (cert := .double 5 12 14 17 14 17 12) (by decide +kernel)

private theorem sector0placement0bbaabaaaabba_excluded : Excluded (pack [273] [98] [161, 273] [273] [84, 98, 140, 266] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 3 sector0placement0bbaabaaaabbaa_excluded sector0placement0bbaabaaaabbab_excluded

private theorem sector0placement0bbaabaaaabbb_excluded : Excluded (pack [273] [98] [161, 273] [273] [161, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 8 14 17 14 17 8) (by decide +kernel)

private theorem sector0placement0bbaabaaaabb_excluded : Excluded (pack [273] [98] [161, 273] [273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 0 sector0placement0bbaabaaaabba_excluded sector0placement0bbaabaaaabbb_excluded

private theorem sector0placement0bbaabaaaab_excluded : Excluded (pack [273] [98] [84, 98, 140, 161, 266, 273] [273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector0placement0bbaabaaaaba_excluded sector0placement0bbaabaaaabb_excluded

private theorem sector0placement0bbaabaaaa_excluded : Excluded (pack [273] [98] [84, 98, 140, 161, 266, 273] [140, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 0 sector0placement0bbaabaaaaa_excluded sector0placement0bbaabaaaab_excluded

private theorem sector0placement0bbaabaaab_excluded : Excluded (pack [273] [98] [84, 98, 140, 161, 266, 273] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 7 10 11 17 11 17 10) (by decide +kernel)

private theorem sector0placement0bbaabaaa_excluded : Excluded (pack [273] [98] [84, 98, 140, 161, 266, 273] [84, 140, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 6 sector0placement0bbaabaaaa_excluded sector0placement0bbaabaaab_excluded

private theorem sector0placement0bbaabaab_excluded : Excluded (pack [273] [98] [84, 98, 140, 161, 266, 273] [161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 6 9 13 17 13 17 9) (by decide +kernel)

private theorem sector0placement0bbaabaa_excluded : Excluded (pack [273] [98] [84, 98, 140, 161, 266, 273] [84, 140, 161, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 5 sector0placement0bbaabaaa_excluded sector0placement0bbaabaab_excluded

private theorem sector0placement0bbaababaaaaaa_excluded : Excluded (pack [273] [266] [140] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 2 (.split 5 0 (.split 4 3 (.split 4 7 (.split 5 5 (.split 5 7 (.split 4 0 (.split 5 1 (.double 5 9 15 12 16 8 12) (.double 5 9 13 12 16 8 16)) (.split 5 1 (.double 8 13 14 17 14 17 13) (.double 5 13 14 8 16 8 12))) (.double 7 13 15 17 15 17 13)) (.double 5 12 16 17 16 17 12)) (.double 7 10 15 17 15 17 10)) (.double 6 9 14 17 14 17 9)) (.double 6 11 14 17 14 17 11)) (.double 5 8 16 17 16 17 8)) (by decide +kernel)

private theorem sector0placement0bbaababaaaaabaa_excluded : Excluded (pack [273] [266] [98, 266] [84] [84, 140, 161, 273] [98, 140, 161, 266]) :=
  verify_sound (cert := .split 2 3 (.split 4 5 (.split 4 6 (.split 5 2 (.split 5 6 (.split 4 0 (.split 5 0 (.double 8 13 16 17 16 17 13) (.double 5 13 16 8 15 8 12)) (.split 5 0 (.double 5 9 14 12 15 8 12) (.double 5 9 13 12 15 8 15))) (.double 7 13 14 17 14 17 13)) (.double 6 11 16 17 16 17 11)) (.double 7 10 14 17 14 17 10)) (.double 6 9 16 17 16 17 9)) (.split 4 3 (.split 4 8 (.split 5 0 (.split 5 8 (.split 4 0 (.split 5 1 (.double 5 9 13 12 15 8 15) (.double 5 9 16 12 15 8 12)) (.split 5 1 (.double 5 13 14 8 15 8 12) (.double 8 13 14 17 14 17 13))) (.double 7 13 16 17 16 17 13)) (.double 6 11 14 17 14 17 11)) (.double 7 10 16 17 16 17 10)) (.double 6 9 14 17 14 17 9))) (by decide +kernel)

private theorem sector0placement0bbaababaaaaabab_excluded : Excluded (pack [273] [266] [98, 266] [84] [84, 140, 161, 273] [84, 273]) :=
  verify_sound (cert := .double 5 12 15 17 15 17 12) (by decide +kernel)

private theorem sector0placement0bbaababaaaaaba_excluded : Excluded (pack [273] [266] [98, 266] [84] [84, 140, 161, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 4 sector0placement0bbaababaaaaabaa_excluded sector0placement0bbaababaaaaabab_excluded

private theorem sector0placement0bbaababaaaaabb_excluded : Excluded (pack [273] [266] [98, 266] [84] [98, 266] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 8 15 17 15 17 8) (by decide +kernel)

private theorem sector0placement0bbaababaaaaab_excluded : Excluded (pack [273] [266] [98, 266] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 1 sector0placement0bbaababaaaaaba_excluded sector0placement0bbaababaaaaabb_excluded

private theorem sector0placement0bbaababaaaaa_excluded : Excluded (pack [273] [266] [98, 140, 266] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 1 sector0placement0bbaababaaaaaa_excluded sector0placement0bbaababaaaaab_excluded

private theorem sector0placement0bbaababaaaab_excluded : Excluded (pack [273] [266] [84] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 2 (.split 5 1 (.split 4 4 (.split 4 6 (.split 5 5 (.split 5 6 (.split 4 0 (.split 5 0 (.double 8 13 15 17 15 17 13) (.double 5 13 15 8 16 8 12)) (.split 5 0 (.double 5 9 14 12 16 8 12) (.double 5 9 13 12 16 8 16))) (.double 7 13 14 17 14 17 13)) (.double 5 12 16 17 16 17 12)) (.double 7 10 14 17 14 17 10)) (.double 6 9 15 17 15 17 9)) (.double 6 11 15 17 15 17 11)) (.double 5 8 16 17 16 17 8)) (by decide +kernel)

private theorem sector0placement0bbaababaaaa_excluded : Excluded (pack [273] [266] [84, 98, 140, 266] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 4 sector0placement0bbaababaaaaa_excluded sector0placement0bbaababaaaab_excluded

private theorem sector0placement0bbaababaaabaa_excluded : Excluded (pack [273] [266] [161, 273] [84] [84, 98, 140, 266] [84, 98, 161, 273]) :=
  verify_sound (cert := .split 2 4 (.split 4 5 (.split 4 7 (.split 5 2 (.split 5 7 (.split 4 1 (.split 5 0 (.double 5 13 16 8 14 8 12) (.double 8 13 16 17 16 17 13)) (.split 5 0 (.double 5 9 13 12 14 8 14) (.double 5 9 15 12 14 8 12))) (.double 7 13 15 17 15 17 13)) (.double 6 11 16 17 16 17 11)) (.double 7 10 15 17 15 17 10)) (.double 6 9 16 17 16 17 9)) (.split 4 4 (.split 4 8 (.split 5 1 (.split 5 8 (.split 4 1 (.split 5 0 (.double 5 9 13 12 14 8 14) (.double 5 9 16 12 14 8 12)) (.split 5 0 (.double 5 13 15 8 14 8 12) (.double 8 13 15 17 15 17 13))) (.double 7 13 16 17 16 17 13)) (.double 6 11 15 17 15 17 11)) (.double 7 10 16 17 16 17 10)) (.double 6 9 15 17 15 17 9))) (by decide +kernel)

private theorem sector0placement0bbaababaaabab_excluded : Excluded (pack [273] [266] [161, 273] [84] [84, 98, 140, 266] [140, 266]) :=
  verify_sound (cert := .double 5 12 14 17 14 17 12) (by decide +kernel)

private theorem sector0placement0bbaababaaaba_excluded : Excluded (pack [273] [266] [161, 273] [84] [84, 98, 140, 266] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 3 sector0placement0bbaababaaabaa_excluded sector0placement0bbaababaaabab_excluded

private theorem sector0placement0bbaababaaabb_excluded : Excluded (pack [273] [266] [161, 273] [84] [161, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 8 14 17 14 17 8) (by decide +kernel)

private theorem sector0placement0bbaababaaab_excluded : Excluded (pack [273] [266] [161, 273] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 0 sector0placement0bbaababaaaba_excluded sector0placement0bbaababaaabb_excluded

private theorem sector0placement0bbaababaaa_excluded : Excluded (pack [273] [266] [84, 98, 140, 161, 266, 273] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector0placement0bbaababaaaa_excluded sector0placement0bbaababaaab_excluded

private theorem sector0placement0bbaababaabaaa_excluded : Excluded (pack [273] [266] [140] [161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 2 (.split 5 0 (.split 4 3 (.split 4 7 (.split 5 5 (.split 5 7 (.split 4 0 (.split 5 1 (.double 5 11 15 8 16 8 12) (.double 8 11 15 17 15 17 11)) (.split 5 1 (.double 5 10 11 12 16 8 16) (.double 5 10 14 12 16 8 12))) (.double 7 13 15 17 15 17 13)) (.double 5 12 16 17 16 17 12)) (.double 7 10 15 17 15 17 10)) (.double 6 9 14 17 14 17 9)) (.double 6 11 14 17 14 17 11)) (.double 5 8 16 17 16 17 8)) (by decide +kernel)

private theorem sector0placement0bbaababaabaabaa_excluded : Excluded (pack [273] [266] [98, 266] [161] [84, 140, 161, 273] [98, 140, 161, 266]) :=
  verify_sound (cert := .split 2 3 (.split 4 5 (.split 4 6 (.split 5 2 (.split 5 6 (.split 4 0 (.split 5 0 (.double 5 10 11 12 15 8 15) (.double 5 10 16 12 15 8 12)) (.split 5 0 (.double 5 11 14 8 15 8 12) (.double 8 11 14 17 14 17 11))) (.double 7 13 14 17 14 17 13)) (.double 6 11 16 17 16 17 11)) (.double 7 10 14 17 14 17 10)) (.double 6 9 16 17 16 17 9)) (.split 4 3 (.split 4 8 (.split 5 0 (.split 5 8 (.split 4 0 (.split 5 1 (.double 8 11 16 17 16 17 11) (.double 5 11 16 8 15 8 12)) (.split 5 1 (.double 5 10 14 12 15 8 12) (.double 5 10 11 12 15 8 15))) (.double 7 13 16 17 16 17 13)) (.double 6 11 14 17 14 17 11)) (.double 7 10 16 17 16 17 10)) (.double 6 9 14 17 14 17 9))) (by decide +kernel)

private theorem sector0placement0bbaababaabaabab_excluded : Excluded (pack [273] [266] [98, 266] [161] [84, 140, 161, 273] [84, 273]) :=
  verify_sound (cert := .double 5 12 15 17 15 17 12) (by decide +kernel)

private theorem sector0placement0bbaababaabaaba_excluded : Excluded (pack [273] [266] [98, 266] [161] [84, 140, 161, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 4 sector0placement0bbaababaabaabaa_excluded sector0placement0bbaababaabaabab_excluded

private theorem sector0placement0bbaababaabaabb_excluded : Excluded (pack [273] [266] [98, 266] [161] [98, 266] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 8 15 17 15 17 8) (by decide +kernel)

private theorem sector0placement0bbaababaabaab_excluded : Excluded (pack [273] [266] [98, 266] [161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 1 sector0placement0bbaababaabaaba_excluded sector0placement0bbaababaabaabb_excluded

private theorem sector0placement0bbaababaabaa_excluded : Excluded (pack [273] [266] [98, 140, 266] [161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 1 sector0placement0bbaababaabaaa_excluded sector0placement0bbaababaabaab_excluded

private theorem sector0placement0bbaababaabab_excluded : Excluded (pack [273] [266] [84] [161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 2 (.split 5 1 (.split 4 4 (.split 4 6 (.split 5 5 (.split 5 6 (.split 4 0 (.split 5 0 (.double 5 10 11 12 16 8 16) (.double 5 10 15 12 16 8 12)) (.split 5 0 (.double 5 11 14 8 16 8 12) (.double 8 11 14 17 14 17 11))) (.double 7 13 14 17 14 17 13)) (.double 5 12 16 17 16 17 12)) (.double 7 10 14 17 14 17 10)) (.double 6 9 15 17 15 17 9)) (.double 6 11 15 17 15 17 11)) (.double 5 8 16 17 16 17 8)) (by decide +kernel)

private theorem sector0placement0bbaababaaba_excluded : Excluded (pack [273] [266] [84, 98, 140, 266] [161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 4 sector0placement0bbaababaabaa_excluded sector0placement0bbaababaabab_excluded

private theorem sector0placement0bbaababaabbaa_excluded : Excluded (pack [273] [266] [161, 273] [161] [84, 98, 140, 266] [84, 98, 161, 273]) :=
  verify_sound (cert := .split 2 4 (.split 4 5 (.split 4 7 (.split 5 2 (.split 5 7 (.split 4 1 (.split 5 0 (.double 5 10 16 12 14 8 12) (.double 5 10 11 12 14 8 14)) (.split 5 0 (.double 8 11 15 17 15 17 11) (.double 5 11 15 8 14 8 12))) (.double 7 13 15 17 15 17 13)) (.double 6 11 16 17 16 17 11)) (.double 7 10 15 17 15 17 10)) (.double 6 9 16 17 16 17 9)) (.split 4 4 (.split 4 8 (.split 5 1 (.split 5 8 (.split 4 1 (.split 5 0 (.double 8 11 16 17 16 17 11) (.double 5 11 16 8 14 8 12)) (.split 5 0 (.double 5 10 15 12 14 8 12) (.double 5 10 11 12 14 8 14))) (.double 7 13 16 17 16 17 13)) (.double 6 11 15 17 15 17 11)) (.double 7 10 16 17 16 17 10)) (.double 6 9 15 17 15 17 9))) (by decide +kernel)

private theorem sector0placement0bbaababaabbab_excluded : Excluded (pack [273] [266] [161, 273] [161] [84, 98, 140, 266] [140, 266]) :=
  verify_sound (cert := .double 5 12 14 17 14 17 12) (by decide +kernel)

private theorem sector0placement0bbaababaabba_excluded : Excluded (pack [273] [266] [161, 273] [161] [84, 98, 140, 266] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 3 sector0placement0bbaababaabbaa_excluded sector0placement0bbaababaabbab_excluded

private theorem sector0placement0bbaababaabbb_excluded : Excluded (pack [273] [266] [161, 273] [161] [161, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 8 14 17 14 17 8) (by decide +kernel)

private theorem sector0placement0bbaababaabb_excluded : Excluded (pack [273] [266] [161, 273] [161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 0 sector0placement0bbaababaabba_excluded sector0placement0bbaababaabbb_excluded

private theorem sector0placement0bbaababaab_excluded : Excluded (pack [273] [266] [84, 98, 140, 161, 266, 273] [161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector0placement0bbaababaaba_excluded sector0placement0bbaababaabb_excluded

private theorem sector0placement0bbaababaa_excluded : Excluded (pack [273] [266] [84, 98, 140, 161, 266, 273] [84, 161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 0 sector0placement0bbaababaaa_excluded sector0placement0bbaababaab_excluded

private theorem sector0placement0bbaababab_excluded : Excluded (pack [273] [266] [84, 98, 140, 161, 266, 273] [273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 7 10 13 17 13 17 10) (by decide +kernel)

private theorem sector0placement0bbaababa_excluded : Excluded (pack [273] [266] [84, 98, 140, 161, 266, 273] [84, 161, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 8 sector0placement0bbaababaa_excluded sector0placement0bbaababab_excluded

private theorem sector0placement0bbaababb_excluded : Excluded (pack [273] [266] [84, 98, 140, 161, 266, 273] [140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 6 9 11 17 11 17 9) (by decide +kernel)

private theorem sector0placement0bbaabab_excluded : Excluded (pack [273] [266] [84, 98, 140, 161, 266, 273] [84, 140, 161, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 3 sector0placement0bbaababa_excluded sector0placement0bbaababb_excluded

private theorem sector0placement0bbaaba_excluded : Excluded (pack [273] [98, 266] [84, 98, 140, 161, 266, 273] [84, 140, 161, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 1 3 sector0placement0bbaabaa_excluded sector0placement0bbaabab_excluded

private theorem sector0placement0bbaabb_excluded : Excluded (pack [273] [98, 266] [84, 98, 140, 161, 266, 273] [98, 266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 8 12 17 12 17 8) (by decide +kernel)

private theorem sector0placement0bbaab_excluded : Excluded (pack [273] [98, 266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 1 sector0placement0bbaaba_excluded sector0placement0bbaabb_excluded

private theorem sector0placement0bbaa_excluded : Excluded (pack [273] [98, 140, 266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 1 1 sector0placement0bbaaa_excluded sector0placement0bbaab_excluded

private theorem sector0placement0bbabaaaaaaa_excluded : Excluded (pack [273] [84] [140] [266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 2 (.split 5 1 (.split 4 3 (.split 4 7 (.split 5 3 (.split 5 8 (.split 4 0 (.split 5 0 (.double 8 12 15 17 15 17 12) (.double 5 12 15 8 16 8 13)) (.split 5 0 (.double 5 10 14 13 16 8 13) (.double 5 10 12 13 16 8 16))) (.double 5 13 16 17 16 17 13)) (.double 6 12 14 17 14 17 12)) (.double 7 10 15 17 15 17 10)) (.double 6 9 14 17 14 17 9)) (.double 7 11 15 17 15 17 11)) (.double 5 8 16 17 16 17 8)) (by decide +kernel)

private theorem sector0placement0bbabaaaaaabaa_excluded : Excluded (pack [273] [84] [98, 266] [266] [84, 140, 161, 273] [84, 98, 266, 273]) :=
  verify_sound (cert := .split 2 3 (.split 4 5 (.split 4 6 (.split 5 0 (.split 5 5 (.split 4 0 (.split 5 1 (.double 5 10 12 13 15 8 15) (.double 5 10 16 13 15 8 13)) (.split 5 1 (.double 5 12 14 8 15 8 13) (.double 8 12 14 17 14 17 12))) (.double 6 12 16 17 16 17 12)) (.double 7 11 14 17 14 17 11)) (.double 7 10 14 17 14 17 10)) (.double 6 9 16 17 16 17 9)) (.split 4 3 (.split 4 8 (.split 5 2 (.split 5 3 (.split 4 0 (.split 5 0 (.double 8 12 16 17 16 17 12) (.double 5 12 16 8 15 8 13)) (.split 5 0 (.double 5 10 14 13 15 8 13) (.double 5 10 12 13 15 8 15))) (.double 6 12 14 17 14 17 12)) (.double 7 11 16 17 16 17 11)) (.double 7 10 16 17 16 17 10)) (.double 6 9 14 17 14 17 9))) (by decide +kernel)

private theorem sector0placement0bbabaaaaaabab_excluded : Excluded (pack [273] [84] [98, 266] [266] [84, 140, 161, 273] [140, 161]) :=
  verify_sound (cert := .double 5 13 15 17 15 17 13) (by decide +kernel)

private theorem sector0placement0bbabaaaaaaba_excluded : Excluded (pack [273] [84] [98, 266] [266] [84, 140, 161, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 7 sector0placement0bbabaaaaaabaa_excluded sector0placement0bbabaaaaaabab_excluded

private theorem sector0placement0bbabaaaaaabb_excluded : Excluded (pack [273] [84] [98, 266] [266] [98, 266] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 8 15 17 15 17 8) (by decide +kernel)

private theorem sector0placement0bbabaaaaaab_excluded : Excluded (pack [273] [84] [98, 266] [266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 1 sector0placement0bbabaaaaaaba_excluded sector0placement0bbabaaaaaabb_excluded

private theorem sector0placement0bbabaaaaaa_excluded : Excluded (pack [273] [84] [98, 140, 266] [266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 1 sector0placement0bbabaaaaaaa_excluded sector0placement0bbabaaaaaab_excluded

private theorem sector0placement0bbabaaaaab_excluded : Excluded (pack [273] [84] [84] [266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 2 (.split 5 0 (.split 4 4 (.split 4 6 (.split 5 4 (.split 5 8 (.split 4 0 (.split 5 1 (.double 5 10 15 13 16 8 13) (.double 5 10 12 13 16 8 16)) (.split 5 1 (.double 8 12 14 17 14 17 12) (.double 5 12 14 8 16 8 13))) (.double 5 13 16 17 16 17 13)) (.double 6 12 15 17 15 17 12)) (.double 7 10 14 17 14 17 10)) (.double 6 9 15 17 15 17 9)) (.double 7 11 14 17 14 17 11)) (.double 5 8 16 17 16 17 8)) (by decide +kernel)

private theorem sector0placement0bbabaaaaa_excluded : Excluded (pack [273] [84] [84, 98, 140, 266] [266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 4 sector0placement0bbabaaaaaa_excluded sector0placement0bbabaaaaab_excluded

private theorem sector0placement0bbabaaaabaa_excluded : Excluded (pack [273] [84] [161, 273] [266] [84, 98, 140, 266] [140, 161, 266, 273]) :=
  verify_sound (cert := .split 2 4 (.split 4 5 (.split 4 7 (.split 5 1 (.split 5 5 (.split 4 1 (.split 5 0 (.double 5 10 12 13 14 8 14) (.double 5 10 16 13 14 8 13)) (.split 5 0 (.double 5 12 15 8 14 8 13) (.double 8 12 15 17 15 17 12))) (.double 6 12 16 17 16 17 12)) (.double 7 11 15 17 15 17 11)) (.double 7 10 15 17 15 17 10)) (.double 6 9 16 17 16 17 9)) (.split 4 4 (.split 4 8 (.split 5 2 (.split 5 4 (.split 4 1 (.split 5 0 (.double 5 12 16 8 14 8 13) (.double 8 12 16 17 16 17 12)) (.split 5 0 (.double 5 10 12 13 14 8 14) (.double 5 10 15 13 14 8 13))) (.double 6 12 15 17 15 17 12)) (.double 7 11 16 17 16 17 11)) (.double 7 10 16 17 16 17 10)) (.double 6 9 15 17 15 17 9))) (by decide +kernel)

private theorem sector0placement0bbabaaaabab_excluded : Excluded (pack [273] [84] [161, 273] [266] [84, 98, 140, 266] [84, 98]) :=
  verify_sound (cert := .double 5 13 14 17 14 17 13) (by decide +kernel)

private theorem sector0placement0bbabaaaaba_excluded : Excluded (pack [273] [84] [161, 273] [266] [84, 98, 140, 266] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 6 sector0placement0bbabaaaabaa_excluded sector0placement0bbabaaaabab_excluded

private theorem sector0placement0bbabaaaabb_excluded : Excluded (pack [273] [84] [161, 273] [266] [161, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 8 14 17 14 17 8) (by decide +kernel)

private theorem sector0placement0bbabaaaab_excluded : Excluded (pack [273] [84] [161, 273] [266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 0 sector0placement0bbabaaaaba_excluded sector0placement0bbabaaaabb_excluded

private theorem sector0placement0bbabaaaa_excluded : Excluded (pack [273] [84] [84, 98, 140, 161, 266, 273] [266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector0placement0bbabaaaaa_excluded sector0placement0bbabaaaab_excluded

private theorem sector0placement0bbabaaabaaa_excluded : Excluded (pack [273] [84] [140] [161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 2 (.split 5 1 (.split 4 3 (.split 4 7 (.split 5 3 (.split 5 8 (.split 4 0 (.split 5 0 (.double 5 9 11 13 16 8 16) (.double 5 9 15 13 16 8 13)) (.split 5 0 (.double 5 11 14 8 16 8 13) (.double 8 11 14 17 14 17 11))) (.double 5 13 16 17 16 17 13)) (.double 6 12 14 17 14 17 12)) (.double 7 10 15 17 15 17 10)) (.double 6 9 14 17 14 17 9)) (.double 7 11 15 17 15 17 11)) (.double 5 8 16 17 16 17 8)) (by decide +kernel)

private theorem sector0placement0bbabaaabaabaa_excluded : Excluded (pack [273] [84] [98, 266] [161] [84, 140, 161, 273] [84, 98, 266, 273]) :=
  verify_sound (cert := .split 2 3 (.split 4 5 (.split 4 6 (.split 5 0 (.split 5 5 (.split 4 0 (.split 5 1 (.double 8 11 16 17 16 17 11) (.double 5 11 16 8 15 8 13)) (.split 5 1 (.double 5 9 14 13 15 8 13) (.double 5 9 11 13 15 8 15))) (.double 6 12 16 17 16 17 12)) (.double 7 11 14 17 14 17 11)) (.double 7 10 14 17 14 17 10)) (.double 6 9 16 17 16 17 9)) (.split 4 3 (.split 4 8 (.split 5 2 (.split 5 3 (.split 4 0 (.split 5 0 (.double 5 9 11 13 15 8 15) (.double 5 9 16 13 15 8 13)) (.split 5 0 (.double 5 11 14 8 15 8 13) (.double 8 11 14 17 14 17 11))) (.double 6 12 14 17 14 17 12)) (.double 7 11 16 17 16 17 11)) (.double 7 10 16 17 16 17 10)) (.double 6 9 14 17 14 17 9))) (by decide +kernel)

private theorem sector0placement0bbabaaabaabab_excluded : Excluded (pack [273] [84] [98, 266] [161] [84, 140, 161, 273] [140, 161]) :=
  verify_sound (cert := .double 5 13 15 17 15 17 13) (by decide +kernel)

private theorem sector0placement0bbabaaabaaba_excluded : Excluded (pack [273] [84] [98, 266] [161] [84, 140, 161, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 7 sector0placement0bbabaaabaabaa_excluded sector0placement0bbabaaabaabab_excluded

private theorem sector0placement0bbabaaabaabb_excluded : Excluded (pack [273] [84] [98, 266] [161] [98, 266] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 8 15 17 15 17 8) (by decide +kernel)

private theorem sector0placement0bbabaaabaab_excluded : Excluded (pack [273] [84] [98, 266] [161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 1 sector0placement0bbabaaabaaba_excluded sector0placement0bbabaaabaabb_excluded

private theorem sector0placement0bbabaaabaa_excluded : Excluded (pack [273] [84] [98, 140, 266] [161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 1 sector0placement0bbabaaabaaa_excluded sector0placement0bbabaaabaab_excluded

private theorem sector0placement0bbabaaabab_excluded : Excluded (pack [273] [84] [84] [161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 2 (.split 5 0 (.split 4 4 (.split 4 6 (.split 5 4 (.split 5 8 (.split 4 0 (.split 5 1 (.double 5 11 15 8 16 8 13) (.double 8 11 15 17 15 17 11)) (.split 5 1 (.double 5 9 11 13 16 8 16) (.double 5 9 14 13 16 8 13))) (.double 5 13 16 17 16 17 13)) (.double 6 12 15 17 15 17 12)) (.double 7 10 14 17 14 17 10)) (.double 6 9 15 17 15 17 9)) (.double 7 11 14 17 14 17 11)) (.double 5 8 16 17 16 17 8)) (by decide +kernel)

private theorem sector0placement0bbabaaaba_excluded : Excluded (pack [273] [84] [84, 98, 140, 266] [161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 4 sector0placement0bbabaaabaa_excluded sector0placement0bbabaaabab_excluded

private theorem sector0placement0bbabaaabbaa_excluded : Excluded (pack [273] [84] [161, 273] [161] [84, 98, 140, 266] [140, 161, 266, 273]) :=
  verify_sound (cert := .split 2 4 (.split 4 5 (.split 4 7 (.split 5 1 (.split 5 5 (.split 4 1 (.split 5 0 (.double 8 11 16 17 16 17 11) (.double 5 11 16 8 14 8 13)) (.split 5 0 (.double 5 9 15 13 14 8 13) (.double 5 9 11 13 14 8 14))) (.double 6 12 16 17 16 17 12)) (.double 7 11 15 17 15 17 11)) (.double 7 10 15 17 15 17 10)) (.double 6 9 16 17 16 17 9)) (.split 4 4 (.split 4 8 (.split 5 2 (.split 5 4 (.split 4 1 (.split 5 0 (.double 5 9 16 13 14 8 13) (.double 5 9 11 13 14 8 14)) (.split 5 0 (.double 8 11 15 17 15 17 11) (.double 5 11 15 8 14 8 13))) (.double 6 12 15 17 15 17 12)) (.double 7 11 16 17 16 17 11)) (.double 7 10 16 17 16 17 10)) (.double 6 9 15 17 15 17 9))) (by decide +kernel)

private theorem sector0placement0bbabaaabbab_excluded : Excluded (pack [273] [84] [161, 273] [161] [84, 98, 140, 266] [84, 98]) :=
  verify_sound (cert := .double 5 13 14 17 14 17 13) (by decide +kernel)

private theorem sector0placement0bbabaaabba_excluded : Excluded (pack [273] [84] [161, 273] [161] [84, 98, 140, 266] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 6 sector0placement0bbabaaabbaa_excluded sector0placement0bbabaaabbab_excluded

private theorem sector0placement0bbabaaabbb_excluded : Excluded (pack [273] [84] [161, 273] [161] [161, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 8 14 17 14 17 8) (by decide +kernel)

private theorem sector0placement0bbabaaabb_excluded : Excluded (pack [273] [84] [161, 273] [161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 0 sector0placement0bbabaaabba_excluded sector0placement0bbabaaabbb_excluded

private theorem sector0placement0bbabaaab_excluded : Excluded (pack [273] [84] [84, 98, 140, 161, 266, 273] [161] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 0 sector0placement0bbabaaaba_excluded sector0placement0bbabaaabb_excluded

private theorem sector0placement0bbabaaa_excluded : Excluded (pack [273] [84] [84, 98, 140, 161, 266, 273] [161, 266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 0 sector0placement0bbabaaaa_excluded sector0placement0bbabaaab_excluded

private theorem sector0placement0bbabaab_excluded : Excluded (pack [273] [84] [84, 98, 140, 161, 266, 273] [98] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 7 10 11 17 11 17 10) (by decide +kernel)

private theorem sector0placement0bbabaa_excluded : Excluded (pack [273] [84] [84, 98, 140, 161, 266, 273] [98, 161, 266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 6 sector0placement0bbabaaa_excluded sector0placement0bbabaab_excluded

private theorem sector0placement0bbabab_excluded : Excluded (pack [273] [84] [84, 98, 140, 161, 266, 273] [273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 6 9 12 17 12 17 9) (by decide +kernel)

private theorem sector0placement0bbaba_excluded : Excluded (pack [273] [84] [84, 98, 140, 161, 266, 273] [98, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 4 sector0placement0bbabaa_excluded sector0placement0bbabab_excluded

private theorem sector0placement0bbabb_excluded : Excluded (pack [273] [84] [84, 98, 140, 161, 266, 273] [84, 140] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 8 13 17 13 17 8) (by decide +kernel)

private theorem sector0placement0bbab_excluded : Excluded (pack [273] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 3 2 sector0placement0bbaba_excluded sector0placement0bbabb_excluded

private theorem sector0placement0bba_excluded : Excluded (pack [273] [84, 98, 140, 266] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 1 4 sector0placement0bbaa_excluded sector0placement0bbab_excluded

private theorem sector0placement0bbbaaaaaaaa_excluded : Excluded (pack [273] [161] [140] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 2 (.split 5 2 (.split 4 3 (.split 4 7 (.split 5 4 (.split 5 6 (.split 4 0 (.split 5 0 (.double 5 13 15 8 16 8 11) (.double 8 13 15 17 15 17 13)) (.split 5 0 (.double 5 10 13 11 16 8 16) (.double 5 10 14 11 16 8 11))) (.double 6 13 14 17 14 17 13)) (.double 7 12 15 17 15 17 12)) (.double 7 10 15 17 15 17 10)) (.double 6 9 14 17 14 17 9)) (.double 5 11 16 17 16 17 11)) (.double 5 8 16 17 16 17 8)) (by decide +kernel)

private theorem sector0placement0bbbaaaaaaabaa_excluded : Excluded (pack [273] [161] [98, 266] [84] [84, 140, 161, 273] [84, 140, 161, 273]) :=
  verify_sound (cert := .split 2 3 (.split 4 5 (.split 4 6 (.split 5 3 (.split 5 8 (.split 4 0 (.split 5 0 (.double 5 10 16 11 15 8 11) (.double 5 10 13 11 15 8 15)) (.split 5 0 (.double 8 13 14 17 14 17 13) (.double 5 13 14 8 15 8 11))) (.double 6 13 16 17 16 17 13)) (.double 7 12 14 17 14 17 12)) (.double 7 10 14 17 14 17 10)) (.double 6 9 16 17 16 17 9)) (.split 4 3 (.split 4 8 (.split 5 5 (.split 5 6 (.split 4 0 (.split 5 0 (.double 5 13 16 8 15 8 11) (.double 8 13 16 17 16 17 13)) (.split 5 0 (.double 5 10 13 11 15 8 15) (.double 5 10 14 11 15 8 11))) (.double 6 13 14 17 14 17 13)) (.double 7 12 16 17 16 17 12)) (.double 7 10 16 17 16 17 10)) (.double 6 9 14 17 14 17 9))) (by decide +kernel)

private theorem sector0placement0bbbaaaaaaabab_excluded : Excluded (pack [273] [161] [98, 266] [84] [84, 140, 161, 273] [98, 266]) :=
  verify_sound (cert := .double 5 11 15 17 15 17 11) (by decide +kernel)

private theorem sector0placement0bbbaaaaaaaba_excluded : Excluded (pack [273] [161] [98, 266] [84] [84, 140, 161, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 1 sector0placement0bbbaaaaaaabaa_excluded sector0placement0bbbaaaaaaabab_excluded

private theorem sector0placement0bbbaaaaaaabb_excluded : Excluded (pack [273] [161] [98, 266] [84] [98, 266] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 8 15 17 15 17 8) (by decide +kernel)

private theorem sector0placement0bbbaaaaaaab_excluded : Excluded (pack [273] [161] [98, 266] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 1 sector0placement0bbbaaaaaaaba_excluded sector0placement0bbbaaaaaaabb_excluded

private theorem sector0placement0bbbaaaaaaa_excluded : Excluded (pack [273] [161] [98, 140, 266] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 1 sector0placement0bbbaaaaaaaa_excluded sector0placement0bbbaaaaaaab_excluded

private theorem sector0placement0bbbaaaaaab_excluded : Excluded (pack [273] [161] [84] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 4 2 (.split 5 2 (.split 4 4 (.split 4 6 (.split 5 3 (.split 5 7 (.split 4 0 (.split 5 0 (.double 5 10 15 11 16 8 11) (.double 5 10 13 11 16 8 16)) (.split 5 0 (.double 8 13 14 17 14 17 13) (.double 5 13 14 8 16 8 11))) (.double 6 13 15 17 15 17 13)) (.double 7 12 14 17 14 17 12)) (.double 7 10 14 17 14 17 10)) (.double 6 9 15 17 15 17 9)) (.double 5 11 16 17 16 17 11)) (.double 5 8 16 17 16 17 8)) (by decide +kernel)

private theorem sector0placement0bbbaaaaaa_excluded : Excluded (pack [273] [161] [84, 98, 140, 266] [84] [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 4 sector0placement0bbbaaaaaaa_excluded sector0placement0bbbaaaaaab_excluded

private theorem sector0placement0bbbaaaaabaa_excluded : Excluded (pack [273] [161] [161, 273] [84] [84, 98, 140, 266] [84, 98, 140, 266]) :=
  verify_sound (cert := .split 2 4 (.split 4 5 (.split 4 7 (.split 5 4 (.split 5 8 (.split 4 1 (.split 5 1 (.double 5 10 16 11 14 8 11) (.double 5 10 13 11 14 8 14)) (.split 5 1 (.double 8 13 15 17 15 17 13) (.double 5 13 15 8 14 8 11))) (.double 6 13 16 17 16 17 13)) (.double 7 12 15 17 15 17 12)) (.double 7 10 15 17 15 17 10)) (.double 6 9 16 17 16 17 9)) (.split 4 4 (.split 4 8 (.split 5 5 (.split 5 7 (.split 4 1 (.split 5 1 (.double 5 13 16 8 14 8 11) (.double 8 13 16 17 16 17 13)) (.split 5 1 (.double 5 10 13 11 14 8 14) (.double 5 10 15 11 14 8 11))) (.double 6 13 15 17 15 17 13)) (.double 7 12 16 17 16 17 12)) (.double 7 10 16 17 16 17 10)) (.double 6 9 15 17 15 17 9))) (by decide +kernel)

private theorem sector0placement0bbbaaaaabab_excluded : Excluded (pack [273] [161] [161, 273] [84] [84, 98, 140, 266] [161, 273]) :=
  verify_sound (cert := .double 5 11 14 17 14 17 11) (by decide +kernel)

private theorem sector0placement0bbbaaaaaba_excluded : Excluded (pack [273] [161] [161, 273] [84] [84, 98, 140, 266] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 5 0 sector0placement0bbbaaaaabaa_excluded sector0placement0bbbaaaaabab_excluded

private theorem sector0placement0bbbaaaaabb_excluded : Excluded (pack [273] [161] [161, 273] [84] [161, 273] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 8 14 17 14 17 8) (by decide +kernel)


end DegreeFour
