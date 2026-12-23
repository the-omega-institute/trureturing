/- GID: D5/S3/Combinatorics/Graph/Distances/RadialMoore/DegreeFour/TwoSector
   generality: I
   mirror-B: none(waiver:covered-by-degree-four-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Distances/RadialMoore/DegreeFourRefutation.result; instance=D5/S3/Combinatorics/Graph/Distances/RadialMoore/DegreeFour/Boundary.every_sector_excluded
   digest: Check short-walk exclusion certificates for the listed block choices. -/

module

import all D5.S3.Combinatorics.Graph.Distances.RadialMoore.DegreeFour.TwoSector1

namespace DegreeFour
set_option maxHeartbeats 0
set_option maxRecDepth 10000

set_option cbv.maxSteps 400000
private theorem sector1placement3abbaabaab_excluded : Excluded (pack [161] [84] [148] [84, 98, 140, 161, 266, 273] [265] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 3 2 (.split 5 0 (.split 5 1 (.split 5 3 (.double 6 7 12 1 15 17 15) (.split 3 0 (.double 8 9 12 2 14 17 14) (.double 8 9 16 2 14 5 11))) (.double 7 6 11 1 15 17 15)) (.double 7 6 14 1 15 9 11)) (.double 5 8 13 17 13 17 8)) (by decide +kernel)

private theorem sector1placement3abbaabaa_excluded : Excluded (pack [161] [84, 98, 140, 266] [148] [84, 98, 140, 161, 266, 273] [265] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 1 4 sector1placement3abbaabaaa_excluded sector1placement3abbaabaab_excluded

private theorem sector1placement3abbaabab_excluded : Excluded (pack [161] [161, 273] [148] [84, 98, 140, 161, 266, 273] [265] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 3 0 (.split 5 0 (.split 5 1 (.double 5 11 16 17 16 17 11) (.split 3 3 (.double 6 7 11 1 15 10 15) (.double 7 6 11 1 15 9 15))) (.double 8 9 11 2 14 5 14)) (.double 5 8 11 17 11 17 8)) (by decide +kernel)

private theorem sector1placement3abbaaba_excluded : Excluded (pack [161] [84, 98, 140, 161, 266, 273] [148] [84, 98, 140, 161, 266, 273] [265] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 1 0 sector1placement3abbaabaa_excluded sector1placement3abbaabab_excluded

private theorem sector1placement3abbaabbaa_excluded : Excluded (pack [273] [98, 140, 266] [148] [84, 98, 140, 161, 266, 273] [265] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 1 1 (.split 3 2 (.split 5 0 (.split 5 1 (.split 5 3 (.double 7 6 12 1 15 17 15) (.split 3 0 (.double 8 9 12 2 14 17 14) (.double 8 9 16 2 14 5 11))) (.double 6 7 11 1 15 17 15)) (.double 6 7 14 1 15 9 11)) (.double 5 8 13 17 13 17 8)) (.split 3 1 (.split 5 3 (.split 5 4 (.double 5 12 16 17 16 17 12) (.split 3 4 (.double 7 6 12 1 15 10 15) (.double 6 7 12 1 15 9 15))) (.double 8 9 12 2 14 5 14)) (.double 5 8 12 17 12 17 8))) (by decide +kernel)

private theorem sector1placement3abbaabbab_excluded : Excluded (pack [273] [84] [148] [84, 98, 140, 161, 266, 273] [265] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 3 2 (.split 5 1 (.split 5 0 (.double 7 6 16 1 15 10 11) (.split 5 4 (.split 3 0 (.double 8 9 16 2 14 5 12) (.double 8 9 11 2 14 17 14)) (.double 5 13 16 17 16 17 13))) (.double 7 6 11 1 15 17 15)) (.double 5 8 13 17 13 17 8)) (by decide +kernel)

private theorem sector1placement3abbaabba_excluded : Excluded (pack [273] [84, 98, 140, 266] [148] [84, 98, 140, 161, 266, 273] [265] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 1 4 sector1placement3abbaabbaa_excluded sector1placement3abbaabbab_excluded

private theorem sector1placement3abbaabbb_excluded : Excluded (pack [273] [161, 273] [148] [84, 98, 140, 161, 266, 273] [265] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 3 0 (.split 5 0 (.split 5 1 (.double 5 11 16 17 16 17 11) (.split 3 3 (.double 7 6 11 1 15 10 15) (.double 6 7 11 1 15 9 15))) (.double 8 9 11 2 14 5 14)) (.double 5 8 11 17 11 17 8)) (by decide +kernel)

private theorem sector1placement3abbaabb_excluded : Excluded (pack [273] [84, 98, 140, 161, 266, 273] [148] [84, 98, 140, 161, 266, 273] [265] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 1 0 sector1placement3abbaabba_excluded sector1placement3abbaabbb_excluded

private theorem sector1placement3abbaab_excluded : Excluded (pack [161, 273] [84, 98, 140, 161, 266, 273] [148] [84, 98, 140, 161, 266, 273] [265] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 0 4 sector1placement3abbaaba_excluded sector1placement3abbaabb_excluded

private theorem sector1placement3abbaa_excluded : Excluded (pack [98, 161, 273] [84, 98, 140, 161, 266, 273] [148] [84, 98, 140, 161, 266, 273] [265] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 0 0 sector1placement3abbaaa_excluded sector1placement3abbaab_excluded

private theorem sector1placement3abbaba_excluded : Excluded (pack [266] [84, 98, 140, 266] [148] [84, 98, 140, 161, 266, 273] [265] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 1 4 (.split 1 1 (.split 3 0 (.split 5 0 (.split 5 1 (.split 3 3 (.double 10 11 16 17 16 17 11) (.double 9 8 16 2 14 5 11)) (.double 6 7 11 1 15 17 15)) (.double 6 7 14 1 15 8 11)) (.double 6 7 8 1 15 17 11)) (.split 3 4 (.split 5 3 (.split 5 4 (.double 5 12 16 17 16 17 12) (.split 3 1 (.double 7 6 12 1 15 10 15) (.double 6 7 12 1 15 8 15))) (.double 9 8 12 2 14 5 14)) (.double 5 9 12 17 12 17 9))) (.split 3 1 (.split 5 1 (.split 5 0 (.double 7 6 16 1 15 10 11) (.split 5 4 (.split 3 0 (.double 6 7 13 1 15 8 15) (.double 8 9 11 2 14 17 14)) (.double 5 13 16 17 16 17 13))) (.double 7 6 11 1 15 17 15)) (.double 6 7 8 1 15 17 12))) (by decide +kernel)

private theorem sector1placement3abbabb_excluded : Excluded (pack [266] [161, 273] [148] [84, 98, 140, 161, 266, 273] [265] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 3 3 (.split 5 0 (.split 5 1 (.double 5 11 16 17 16 17 11) (.split 3 0 (.double 7 6 11 1 15 10 15) (.double 6 7 11 1 15 8 15))) (.double 9 8 11 2 14 5 14)) (.double 5 9 11 17 11 17 9)) (by decide +kernel)

private theorem sector1placement3abbab_excluded : Excluded (pack [266] [84, 98, 140, 161, 266, 273] [148] [84, 98, 140, 161, 266, 273] [265] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 1 0 sector1placement3abbaba_excluded sector1placement3abbabb_excluded

private theorem sector1placement3abba_excluded : Excluded (pack [98, 161, 266, 273] [84, 98, 140, 161, 266, 273] [148] [84, 98, 140, 161, 266, 273] [265] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 0 3 sector1placement3abbaa_excluded sector1placement3abbab_excluded

private theorem sector1placement3abbb_excluded : Excluded (pack [84, 140] [84, 98, 140, 161, 266, 273] [148] [84, 98, 140, 161, 266, 273] [265] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 5 10 16 17 16 17 10) (by decide +kernel)

private theorem sector1placement3abb_excluded : Excluded (pack [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [148] [84, 98, 140, 161, 266, 273] [265] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 0 2 sector1placement3abba_excluded sector1placement3abbb_excluded

private theorem sector1placement3ab_excluded : Excluded (pack [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [148] [84, 98, 140, 161, 266, 273] [97, 265] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 3 sector1placement3aba_excluded sector1placement3abb_excluded

private theorem sector1placement3a_excluded : Excluded (pack [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [148] [84, 98, 140, 161, 266, 273] [76, 97, 265] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 0 sector1placement3aa_excluded sector1placement3ab_excluded

private theorem sector1placement3baaaaaa_excluded : Excluded (pack [84] [84, 98, 140, 266] [162] [84, 98, 140, 161, 266, 273] [76] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 1 4 (.split 1 1 (.split 3 1 (.split 5 0 (.split 5 1 (.double 6 11 16 17 16 17 11) (.split 5 3 (.double 5 7 14 1 15 10 13) (.split 3 0 (.double 8 13 16 17 16 17 13) (.double 7 5 11 1 15 8 15)))) (.double 9 10 11 2 14 6 14)) (.double 7 5 8 1 15 17 12)) (.split 3 7 (.split 5 3 (.split 5 4 (.split 3 1 (.double 9 10 16 2 14 6 12) (.double 8 12 16 17 16 17 12)) (.double 5 7 12 1 15 17 15)) (.double 5 7 14 1 15 10 12)) (.double 5 7 10 1 15 17 12))) (.split 3 0 (.split 5 1 (.split 5 0 (.double 7 5 16 1 15 8 11) (.split 3 3 (.double 10 9 11 2 14 17 14) (.double 9 10 11 2 14 17 14))) (.double 7 5 11 1 15 17 15)) (.double 7 5 8 1 15 17 11))) (by decide +kernel)

private theorem sector1placement3baaaaab_excluded : Excluded (pack [84] [161, 273] [162] [84, 98, 140, 161, 266, 273] [76] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 3 6 (.split 5 0 (.split 5 1 (.split 3 0 (.double 9 10 16 2 14 6 11) (.double 8 11 16 17 16 17 11)) (.double 5 7 11 1 15 17 15)) (.double 5 7 14 1 15 10 11)) (.double 5 7 10 1 15 17 11)) (by decide +kernel)

private theorem sector1placement3baaaaa_excluded : Excluded (pack [84] [84, 98, 140, 161, 266, 273] [162] [84, 98, 140, 161, 266, 273] [76] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 1 0 sector1placement3baaaaaa_excluded sector1placement3baaaaab_excluded

private theorem sector1placement3baaaabaaa_excluded : Excluded (pack [161] [98, 140, 266] [162] [84, 98, 140, 161, 266, 273] [76] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 1 1 (.split 3 2 (.split 5 0 (.split 5 1 (.double 6 11 16 17 16 17 11) (.split 5 3 (.split 3 0 (.double 8 12 16 17 16 17 12) (.double 5 7 11 1 15 8 15)) (.double 5 7 16 1 15 8 13))) (.double 10 9 11 2 14 6 14)) (.double 5 7 8 1 15 17 13)) (.split 3 1 (.split 5 4 (.split 5 3 (.double 5 7 16 1 15 8 12) (.split 3 4 (.double 10 9 12 2 14 17 14) (.double 9 10 12 2 14 17 14))) (.double 5 7 12 1 15 17 15)) (.double 5 7 8 1 15 17 12))) (by decide +kernel)

private theorem sector1placement3baaaabaab_excluded : Excluded (pack [161] [84] [162] [84, 98, 140, 161, 266, 273] [76] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 3 2 (.split 5 0 (.split 5 1 (.split 5 3 (.split 3 0 (.double 5 7 12 1 15 8 15) (.double 8 11 16 17 16 17 11)) (.double 5 7 13 1 15 17 15)) (.double 7 5 11 1 15 17 15)) (.double 7 5 14 1 15 9 11)) (.double 5 7 8 1 15 17 13)) (by decide +kernel)

private theorem sector1placement3baaaabaa_excluded : Excluded (pack [161] [84, 98, 140, 266] [162] [84, 98, 140, 161, 266, 273] [76] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 1 4 sector1placement3baaaabaaa_excluded sector1placement3baaaabaab_excluded

private theorem sector1placement3baaaabab_excluded : Excluded (pack [161] [161, 273] [162] [84, 98, 140, 161, 266, 273] [76] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 3 0 (.split 5 1 (.split 5 0 (.double 5 7 16 1 15 8 11) (.split 3 3 (.double 10 9 11 2 14 17 14) (.double 9 10 11 2 14 17 14))) (.double 5 7 11 1 15 17 15)) (.double 5 7 8 1 15 17 11)) (by decide +kernel)

private theorem sector1placement3baaaaba_excluded : Excluded (pack [161] [84, 98, 140, 161, 266, 273] [162] [84, 98, 140, 161, 266, 273] [76] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 1 0 sector1placement3baaaabaa_excluded sector1placement3baaaabab_excluded

private theorem sector1placement3baaaabbaa_excluded : Excluded (pack [273] [98, 140, 266] [162] [84, 98, 140, 161, 266, 273] [76] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 1 1 (.split 3 2 (.split 5 0 (.split 5 1 (.double 6 11 16 17 16 17 11) (.split 5 3 (.split 3 0 (.double 8 12 16 17 16 17 12) (.double 5 7 11 1 15 8 15)) (.double 5 7 16 1 15 8 13))) (.double 9 10 11 2 14 6 14)) (.double 5 7 8 1 15 17 13)) (.split 3 1 (.split 5 4 (.split 5 3 (.double 5 7 16 1 15 8 12) (.split 3 4 (.double 10 9 12 2 14 17 14) (.double 9 10 12 2 14 17 14))) (.double 5 7 12 1 15 17 15)) (.double 5 7 8 1 15 17 12))) (by decide +kernel)

private theorem sector1placement3baaaabbab_excluded : Excluded (pack [273] [84] [162] [84, 98, 140, 161, 266, 273] [76] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 3 2 (.split 5 0 (.split 5 1 (.split 5 3 (.split 3 0 (.double 5 7 12 1 15 8 15) (.double 8 11 16 17 16 17 11)) (.double 5 7 13 1 15 17 15)) (.double 7 5 11 1 15 17 15)) (.double 7 5 14 1 15 10 11)) (.double 5 7 8 1 15 17 13)) (by decide +kernel)

private theorem sector1placement3baaaabba_excluded : Excluded (pack [273] [84, 98, 140, 266] [162] [84, 98, 140, 161, 266, 273] [76] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 1 4 sector1placement3baaaabbaa_excluded sector1placement3baaaabbab_excluded

private theorem sector1placement3baaaabbb_excluded : Excluded (pack [273] [161, 273] [162] [84, 98, 140, 161, 266, 273] [76] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 3 0 (.split 5 1 (.split 5 0 (.double 5 7 16 1 15 8 11) (.split 3 3 (.double 10 9 11 2 14 17 14) (.double 9 10 11 2 14 17 14))) (.double 5 7 11 1 15 17 15)) (.double 5 7 8 1 15 17 11)) (by decide +kernel)

private theorem sector1placement3baaaabb_excluded : Excluded (pack [273] [84, 98, 140, 161, 266, 273] [162] [84, 98, 140, 161, 266, 273] [76] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 1 0 sector1placement3baaaabba_excluded sector1placement3baaaabbb_excluded

private theorem sector1placement3baaaab_excluded : Excluded (pack [161, 273] [84, 98, 140, 161, 266, 273] [162] [84, 98, 140, 161, 266, 273] [76] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 0 4 sector1placement3baaaaba_excluded sector1placement3baaaabb_excluded

private theorem sector1placement3baaaa_excluded : Excluded (pack [84, 161, 273] [84, 98, 140, 161, 266, 273] [162] [84, 98, 140, 161, 266, 273] [76] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 0 0 sector1placement3baaaaa_excluded sector1placement3baaaab_excluded

private theorem sector1placement3baaaba_excluded : Excluded (pack [98] [84, 98, 140, 266] [162] [84, 98, 140, 161, 266, 273] [76] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 1 4 (.split 1 1 (.split 3 1 (.split 5 0 (.split 5 1 (.double 6 11 16 17 16 17 11) (.split 5 3 (.double 5 7 14 1 15 9 13) (.split 3 0 (.double 8 13 16 17 16 17 13) (.double 7 5 11 1 15 8 15)))) (.double 10 9 11 2 14 6 14)) (.double 7 5 8 1 15 17 12)) (.split 3 4 (.split 5 3 (.split 5 4 (.split 3 1 (.double 10 9 16 2 14 6 12) (.double 8 12 16 17 16 17 12)) (.double 5 7 12 1 15 17 15)) (.double 5 7 14 1 15 9 12)) (.double 5 7 9 1 15 17 12))) (.split 3 0 (.split 5 1 (.split 5 0 (.double 7 5 16 1 15 8 11) (.split 3 3 (.double 10 9 11 2 14 17 14) (.double 9 10 11 2 14 17 14))) (.double 7 5 11 1 15 17 15)) (.double 7 5 8 1 15 17 11))) (by decide +kernel)

private theorem sector1placement3baaabb_excluded : Excluded (pack [98] [161, 273] [162] [84, 98, 140, 161, 266, 273] [76] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 3 3 (.split 5 0 (.split 5 1 (.split 3 0 (.double 10 9 16 2 14 6 11) (.double 8 11 16 17 16 17 11)) (.double 5 7 11 1 15 17 15)) (.double 5 7 14 1 15 9 11)) (.double 5 7 9 1 15 17 11)) (by decide +kernel)

private theorem sector1placement3baaab_excluded : Excluded (pack [98] [84, 98, 140, 161, 266, 273] [162] [84, 98, 140, 161, 266, 273] [76] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 1 0 sector1placement3baaaba_excluded sector1placement3baaabb_excluded

private theorem sector1placement3baaa_excluded : Excluded (pack [84, 98, 161, 273] [84, 98, 140, 161, 266, 273] [162] [84, 98, 140, 161, 266, 273] [76] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 0 1 sector1placement3baaaa_excluded sector1placement3baaab_excluded

private theorem sector1placement3baab_excluded : Excluded (pack [140, 266] [84, 98, 140, 161, 266, 273] [162] [84, 98, 140, 161, 266, 273] [76] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 6 8 16 17 16 17 8) (by decide +kernel)

private theorem sector1placement3baa_excluded : Excluded (pack [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [162] [84, 98, 140, 161, 266, 273] [76] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 0 3 sector1placement3baaa_excluded sector1placement3baab_excluded

private theorem sector1placement3babaaaaa_excluded : Excluded (pack [140] [84, 98, 140, 266] [162] [84, 98, 140, 161, 266, 273] [97] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 1 4 (.split 1 1 (.split 3 0 (.split 5 0 (.split 5 1 (.double 6 11 16 17 16 17 11) (.split 3 3 (.double 5 7 11 1 15 10 15) (.double 7 5 11 1 15 9 15))) (.double 8 10 11 2 14 6 14)) (.double 6 8 11 17 11 17 8)) (.split 3 7 (.split 5 3 (.split 5 4 (.split 3 1 (.double 9 12 16 17 16 17 12) (.double 8 10 16 2 14 6 12)) (.double 5 7 12 1 15 17 15)) (.double 5 7 14 1 15 10 12)) (.double 5 7 10 1 15 17 12))) (.split 3 1 (.split 5 1 (.split 5 0 (.double 7 5 16 1 15 9 11) (.split 5 4 (.double 5 7 13 1 15 17 15) (.split 3 0 (.double 8 10 16 2 14 6 13) (.double 8 10 11 2 14 17 14)))) (.double 7 5 11 1 15 17 15)) (.double 6 8 12 17 12 17 8))) (by decide +kernel)

private theorem sector1placement3babaaaab_excluded : Excluded (pack [140] [161, 273] [162] [84, 98, 140, 161, 266, 273] [97] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 3 6 (.split 5 0 (.split 5 1 (.split 3 0 (.double 9 11 16 17 16 17 11) (.double 8 10 16 2 14 6 11)) (.double 5 7 11 1 15 17 15)) (.double 5 7 14 1 15 10 11)) (.double 5 7 10 1 15 17 11)) (by decide +kernel)

private theorem sector1placement3babaaaa_excluded : Excluded (pack [140] [84, 98, 140, 161, 266, 273] [162] [84, 98, 140, 161, 266, 273] [97] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 1 0 sector1placement3babaaaaa_excluded sector1placement3babaaaab_excluded

private theorem sector1placement3babaaabaa_excluded : Excluded (pack [98] [84, 98, 140, 266] [162] [84, 98, 140, 161, 266, 273] [97] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 1 4 (.split 1 1 (.split 3 1 (.split 5 0 (.split 5 1 (.double 6 11 16 17 16 17 11) (.split 5 3 (.split 3 0 (.double 8 10 13 2 14 17 14) (.double 7 5 11 1 15 8 15)) (.double 5 7 16 1 15 9 13))) (.double 10 8 11 2 14 6 14)) (.double 7 5 8 1 15 17 12)) (.split 3 4 (.split 5 4 (.split 5 3 (.double 5 7 16 1 15 9 12) (.split 3 1 (.double 10 8 12 2 14 17 14) (.double 8 10 12 2 14 17 14))) (.double 5 7 12 1 15 17 15)) (.double 5 7 9 1 15 17 12))) (.split 3 0 (.split 5 0 (.split 5 1 (.split 3 3 (.double 10 8 16 2 14 6 11) (.double 9 11 16 17 16 17 11)) (.double 7 5 11 1 15 17 15)) (.double 7 5 14 1 15 8 11)) (.double 7 5 8 1 15 17 11))) (by decide +kernel)

private theorem sector1placement3babaaabab_excluded : Excluded (pack [98] [161, 273] [162] [84, 98, 140, 161, 266, 273] [97] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 3 3 (.split 5 1 (.split 5 0 (.double 5 7 16 1 15 9 11) (.split 3 0 (.double 10 8 11 2 14 17 14) (.double 8 10 11 2 14 17 14))) (.double 5 7 11 1 15 17 15)) (.double 5 7 9 1 15 17 11)) (by decide +kernel)

private theorem sector1placement3babaaaba_excluded : Excluded (pack [98] [84, 98, 140, 161, 266, 273] [162] [84, 98, 140, 161, 266, 273] [97] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 1 0 sector1placement3babaaabaa_excluded sector1placement3babaaabab_excluded

private theorem sector1placement3babaaabba_excluded : Excluded (pack [266] [84, 98, 140, 266] [162] [84, 98, 140, 161, 266, 273] [97] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 1 4 (.split 1 1 (.split 3 0 (.split 5 0 (.split 5 1 (.double 6 11 16 17 16 17 11) (.split 3 3 (.double 7 5 11 1 15 10 15) (.double 5 7 11 1 15 9 15))) (.double 8 10 11 2 14 6 14)) (.double 6 8 11 17 11 17 8)) (.split 3 4 (.split 5 4 (.split 5 3 (.double 5 7 16 1 15 9 12) (.split 3 1 (.double 10 8 12 2 14 17 14) (.double 8 10 12 2 14 17 14))) (.double 5 7 12 1 15 17 15)) (.double 5 7 9 1 15 17 12))) (.split 3 1 (.split 5 0 (.split 5 1 (.split 5 3 (.split 3 0 (.double 8 10 13 2 14 17 14) (.double 8 10 16 2 14 6 11)) (.double 5 7 13 1 15 17 15)) (.double 7 5 11 1 15 17 15)) (.double 7 5 14 1 15 10 11)) (.double 6 8 12 17 12 17 8))) (by decide +kernel)

private theorem sector1placement3babaaabbb_excluded : Excluded (pack [266] [161, 273] [162] [84, 98, 140, 161, 266, 273] [97] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 3 3 (.split 5 1 (.split 5 0 (.double 5 7 16 1 15 9 11) (.split 3 0 (.double 10 8 11 2 14 17 14) (.double 8 10 11 2 14 17 14))) (.double 5 7 11 1 15 17 15)) (.double 5 7 9 1 15 17 11)) (by decide +kernel)

private theorem sector1placement3babaaabb_excluded : Excluded (pack [266] [84, 98, 140, 161, 266, 273] [162] [84, 98, 140, 161, 266, 273] [97] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 1 0 sector1placement3babaaabba_excluded sector1placement3babaaabbb_excluded

private theorem sector1placement3babaaab_excluded : Excluded (pack [98, 266] [84, 98, 140, 161, 266, 273] [162] [84, 98, 140, 161, 266, 273] [97] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 0 3 sector1placement3babaaaba_excluded sector1placement3babaaabb_excluded

private theorem sector1placement3babaaa_excluded : Excluded (pack [98, 140, 266] [84, 98, 140, 161, 266, 273] [162] [84, 98, 140, 161, 266, 273] [97] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 0 1 sector1placement3babaaaa_excluded sector1placement3babaaab_excluded

private theorem sector1placement3babaabaa_excluded : Excluded (pack [161] [98, 140, 266] [162] [84, 98, 140, 161, 266, 273] [97] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 1 1 (.split 3 2 (.split 5 0 (.split 5 1 (.double 6 11 16 17 16 17 11) (.split 5 3 (.double 5 7 14 1 15 8 13) (.split 3 0 (.double 8 10 12 2 14 17 14) (.double 5 7 11 1 15 8 15)))) (.double 10 8 11 2 14 6 14)) (.double 5 7 8 1 15 17 13)) (.split 3 1 (.split 5 3 (.split 5 4 (.split 3 4 (.double 10 8 16 2 14 6 12) (.double 9 12 16 17 16 17 12)) (.double 5 7 12 1 15 17 15)) (.double 5 7 14 1 15 8 12)) (.double 5 7 8 1 15 17 12))) (by decide +kernel)

private theorem sector1placement3babaabab_excluded : Excluded (pack [161] [84] [162] [84, 98, 140, 161, 266, 273] [97] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 3 2 (.split 5 1 (.split 5 0 (.double 7 5 16 1 15 9 11) (.split 5 4 (.double 5 7 13 1 15 17 15) (.split 3 0 (.double 5 7 12 1 15 8 15) (.double 8 10 11 2 14 17 14)))) (.double 7 5 11 1 15 17 15)) (.double 5 7 8 1 15 17 13)) (by decide +kernel)

private theorem sector1placement3babaaba_excluded : Excluded (pack [161] [84, 98, 140, 266] [162] [84, 98, 140, 161, 266, 273] [97] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 1 4 sector1placement3babaabaa_excluded sector1placement3babaabab_excluded

private theorem sector1placement3babaabb_excluded : Excluded (pack [161] [161, 273] [162] [84, 98, 140, 161, 266, 273] [97] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 3 0 (.split 5 0 (.split 5 1 (.split 3 3 (.double 10 8 16 2 14 6 11) (.double 9 11 16 17 16 17 11)) (.double 5 7 11 1 15 17 15)) (.double 5 7 14 1 15 8 11)) (.double 5 7 8 1 15 17 11)) (by decide +kernel)

private theorem sector1placement3babaab_excluded : Excluded (pack [161] [84, 98, 140, 161, 266, 273] [162] [84, 98, 140, 161, 266, 273] [97] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 1 0 sector1placement3babaaba_excluded sector1placement3babaabb_excluded

private theorem sector1placement3babaa_excluded : Excluded (pack [98, 140, 161, 266] [84, 98, 140, 161, 266, 273] [162] [84, 98, 140, 161, 266, 273] [97] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 0 0 sector1placement3babaaa_excluded sector1placement3babaab_excluded

private theorem sector1placement3babab_excluded : Excluded (pack [84, 273] [84, 98, 140, 161, 266, 273] [162] [84, 98, 140, 161, 266, 273] [97] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 6 9 16 17 16 17 9) (by decide +kernel)

private theorem sector1placement3baba_excluded : Excluded (pack [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [162] [84, 98, 140, 161, 266, 273] [97] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 0 4 sector1placement3babaa_excluded sector1placement3babab_excluded

private theorem sector1placement3babbaaaaa_excluded : Excluded (pack [84] [84, 98, 140, 266] [162] [84, 98, 140, 161, 266, 273] [265] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 1 4 (.split 1 1 (.split 3 1 (.split 5 0 (.split 5 1 (.double 6 11 16 17 16 17 11) (.split 5 3 (.split 3 0 (.double 8 9 13 2 14 17 14) (.double 7 5 11 1 15 8 15)) (.double 5 7 16 1 15 10 13))) (.double 9 8 11 2 14 6 14)) (.double 7 5 8 1 15 17 12)) (.split 3 7 (.split 5 4 (.split 5 3 (.double 5 7 16 1 15 10 12) (.split 3 1 (.double 9 8 12 2 14 17 14) (.double 8 9 12 2 14 17 14))) (.double 5 7 12 1 15 17 15)) (.double 5 7 10 1 15 17 12))) (.split 3 0 (.split 5 0 (.split 5 1 (.split 3 3 (.double 10 11 16 17 16 17 11) (.double 9 8 16 2 14 6 11)) (.double 7 5 11 1 15 17 15)) (.double 7 5 14 1 15 8 11)) (.double 7 5 8 1 15 17 11))) (by decide +kernel)

private theorem sector1placement3babbaaaab_excluded : Excluded (pack [84] [161, 273] [162] [84, 98, 140, 161, 266, 273] [265] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 3 6 (.split 5 1 (.split 5 0 (.double 5 7 16 1 15 10 11) (.split 3 0 (.double 9 8 11 2 14 17 14) (.double 8 9 11 2 14 17 14))) (.double 5 7 11 1 15 17 15)) (.double 5 7 10 1 15 17 11)) (by decide +kernel)

private theorem sector1placement3babbaaaa_excluded : Excluded (pack [84] [84, 98, 140, 161, 266, 273] [162] [84, 98, 140, 161, 266, 273] [265] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 1 0 sector1placement3babbaaaaa_excluded sector1placement3babbaaaab_excluded

private theorem sector1placement3babbaaaba_excluded : Excluded (pack [140] [84, 98, 140, 266] [162] [84, 98, 140, 161, 266, 273] [265] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 1 4 (.split 1 1 (.split 3 0 (.split 5 0 (.split 5 1 (.double 6 11 16 17 16 17 11) (.split 3 3 (.double 5 7 11 1 15 10 15) (.double 7 5 11 1 15 9 15))) (.double 8 9 11 2 14 6 14)) (.double 6 8 11 17 11 17 8)) (.split 3 7 (.split 5 4 (.split 5 3 (.double 5 7 16 1 15 10 12) (.split 3 1 (.double 9 8 12 2 14 17 14) (.double 8 9 12 2 14 17 14))) (.double 5 7 12 1 15 17 15)) (.double 5 7 10 1 15 17 12))) (.split 3 1 (.split 5 0 (.split 5 1 (.split 5 3 (.split 3 0 (.double 8 9 13 2 14 17 14) (.double 8 9 16 2 14 6 11)) (.double 5 7 13 1 15 17 15)) (.double 7 5 11 1 15 17 15)) (.double 7 5 14 1 15 9 11)) (.double 6 8 12 17 12 17 8))) (by decide +kernel)

private theorem sector1placement3babbaaabb_excluded : Excluded (pack [140] [161, 273] [162] [84, 98, 140, 161, 266, 273] [265] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 3 6 (.split 5 1 (.split 5 0 (.double 5 7 16 1 15 10 11) (.split 3 0 (.double 9 8 11 2 14 17 14) (.double 8 9 11 2 14 17 14))) (.double 5 7 11 1 15 17 15)) (.double 5 7 10 1 15 17 11)) (by decide +kernel)

private theorem sector1placement3babbaaab_excluded : Excluded (pack [140] [84, 98, 140, 161, 266, 273] [162] [84, 98, 140, 161, 266, 273] [265] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 1 0 sector1placement3babbaaaba_excluded sector1placement3babbaaabb_excluded

private theorem sector1placement3babbaaa_excluded : Excluded (pack [84, 140] [84, 98, 140, 161, 266, 273] [162] [84, 98, 140, 161, 266, 273] [265] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 0 3 sector1placement3babbaaaa_excluded sector1placement3babbaaab_excluded

private theorem sector1placement3babbaaba_excluded : Excluded (pack [266] [84, 98, 140, 266] [162] [84, 98, 140, 161, 266, 273] [265] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 1 4 (.split 1 1 (.split 3 0 (.split 5 0 (.split 5 1 (.double 6 11 16 17 16 17 11) (.split 3 3 (.double 7 5 11 1 15 10 15) (.double 5 7 11 1 15 9 15))) (.double 8 9 11 2 14 6 14)) (.double 6 8 11 17 11 17 8)) (.split 3 4 (.split 5 3 (.split 5 4 (.split 3 1 (.double 10 12 16 17 16 17 12) (.double 8 9 16 2 14 6 12)) (.double 5 7 12 1 15 17 15)) (.double 5 7 14 1 15 9 12)) (.double 5 7 9 1 15 17 12))) (.split 3 1 (.split 5 1 (.split 5 0 (.double 7 5 16 1 15 10 11) (.split 5 4 (.double 5 7 13 1 15 17 15) (.split 3 0 (.double 8 9 16 2 14 6 13) (.double 8 9 11 2 14 17 14)))) (.double 7 5 11 1 15 17 15)) (.double 6 8 12 17 12 17 8))) (by decide +kernel)

private theorem sector1placement3babbaabb_excluded : Excluded (pack [266] [161, 273] [162] [84, 98, 140, 161, 266, 273] [265] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 3 3 (.split 5 0 (.split 5 1 (.split 3 0 (.double 10 11 16 17 16 17 11) (.double 8 9 16 2 14 6 11)) (.double 5 7 11 1 15 17 15)) (.double 5 7 14 1 15 9 11)) (.double 5 7 9 1 15 17 11)) (by decide +kernel)

private theorem sector1placement3babbaab_excluded : Excluded (pack [266] [84, 98, 140, 161, 266, 273] [162] [84, 98, 140, 161, 266, 273] [265] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 1 0 sector1placement3babbaaba_excluded sector1placement3babbaabb_excluded

private theorem sector1placement3babbaa_excluded : Excluded (pack [84, 140, 266] [84, 98, 140, 161, 266, 273] [162] [84, 98, 140, 161, 266, 273] [265] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 0 1 sector1placement3babbaaa_excluded sector1placement3babbaab_excluded

private theorem sector1placement3babbabaa_excluded : Excluded (pack [273] [98, 140, 266] [162] [84, 98, 140, 161, 266, 273] [265] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 1 1 (.split 3 2 (.split 5 0 (.split 5 1 (.double 6 11 16 17 16 17 11) (.split 5 3 (.double 5 7 14 1 15 8 13) (.split 3 0 (.double 8 9 12 2 14 17 14) (.double 5 7 11 1 15 8 15)))) (.double 9 8 11 2 14 6 14)) (.double 5 7 8 1 15 17 13)) (.split 3 1 (.split 5 3 (.split 5 4 (.split 3 4 (.double 10 12 16 17 16 17 12) (.double 9 8 16 2 14 6 12)) (.double 5 7 12 1 15 17 15)) (.double 5 7 14 1 15 8 12)) (.double 5 7 8 1 15 17 12))) (by decide +kernel)

private theorem sector1placement3babbabab_excluded : Excluded (pack [273] [84] [162] [84, 98, 140, 161, 266, 273] [265] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 3 2 (.split 5 1 (.split 5 0 (.double 7 5 16 1 15 10 11) (.split 5 4 (.double 5 7 13 1 15 17 15) (.split 3 0 (.double 5 7 12 1 15 8 15) (.double 8 9 11 2 14 17 14)))) (.double 7 5 11 1 15 17 15)) (.double 5 7 8 1 15 17 13)) (by decide +kernel)

private theorem sector1placement3babbaba_excluded : Excluded (pack [273] [84, 98, 140, 266] [162] [84, 98, 140, 161, 266, 273] [265] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 1 4 sector1placement3babbabaa_excluded sector1placement3babbabab_excluded

private theorem sector1placement3babbabb_excluded : Excluded (pack [273] [161, 273] [162] [84, 98, 140, 161, 266, 273] [265] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 3 0 (.split 5 0 (.split 5 1 (.split 3 3 (.double 10 11 16 17 16 17 11) (.double 9 8 16 2 14 6 11)) (.double 5 7 11 1 15 17 15)) (.double 5 7 14 1 15 8 11)) (.double 5 7 8 1 15 17 11)) (by decide +kernel)

private theorem sector1placement3babbab_excluded : Excluded (pack [273] [84, 98, 140, 161, 266, 273] [162] [84, 98, 140, 161, 266, 273] [265] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 1 0 sector1placement3babbaba_excluded sector1placement3babbabb_excluded

private theorem sector1placement3babba_excluded : Excluded (pack [84, 140, 266, 273] [84, 98, 140, 161, 266, 273] [162] [84, 98, 140, 161, 266, 273] [265] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 0 0 sector1placement3babbaa_excluded sector1placement3babbab_excluded

private theorem sector1placement3babbb_excluded : Excluded (pack [98, 161] [84, 98, 140, 161, 266, 273] [162] [84, 98, 140, 161, 266, 273] [265] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 6 10 16 17 16 17 10) (by decide +kernel)

private theorem sector1placement3babb_excluded : Excluded (pack [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [162] [84, 98, 140, 161, 266, 273] [265] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 0 5 sector1placement3babba_excluded sector1placement3babbb_excluded

private theorem sector1placement3bab_excluded : Excluded (pack [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [162] [84, 98, 140, 161, 266, 273] [97, 265] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 3 sector1placement3baba_excluded sector1placement3babb_excluded

private theorem sector1placement3ba_excluded : Excluded (pack [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [162] [84, 98, 140, 161, 266, 273] [76, 97, 265] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 0 sector1placement3baa_excluded sector1placement3bab_excluded

private theorem sector1placement3bbaaaaa_excluded : Excluded (pack [140] [84, 98, 140, 266] [274] [84, 98, 140, 161, 266, 273] [76] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 1 4 (.split 1 1 (.split 3 0 (.split 5 1 (.split 5 0 (.double 6 5 16 1 15 8 11) (.split 3 3 (.double 10 9 11 2 14 17 14) (.double 9 10 11 2 14 17 14))) (.double 6 5 11 1 15 17 15)) (.double 6 5 8 1 15 17 11)) (.split 3 7 (.split 5 3 (.split 5 4 (.split 3 1 (.double 9 10 16 2 14 7 12) (.double 8 12 16 17 16 17 12)) (.double 5 6 12 1 15 17 15)) (.double 5 6 14 1 15 10 12)) (.double 5 6 10 1 15 17 12))) (.split 3 1 (.split 5 0 (.split 5 1 (.double 7 11 16 17 16 17 11) (.split 5 3 (.double 5 6 14 1 15 10 13) (.split 3 0 (.double 8 13 16 17 16 17 13) (.double 6 5 11 1 15 8 15)))) (.double 9 10 11 2 14 7 14)) (.double 6 5 8 1 15 17 12))) (by decide +kernel)

private theorem sector1placement3bbaaaab_excluded : Excluded (pack [140] [161, 273] [274] [84, 98, 140, 161, 266, 273] [76] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 3 6 (.split 5 0 (.split 5 1 (.split 3 0 (.double 9 10 16 2 14 7 11) (.double 8 11 16 17 16 17 11)) (.double 5 6 11 1 15 17 15)) (.double 5 6 14 1 15 10 11)) (.double 5 6 10 1 15 17 11)) (by decide +kernel)

private theorem sector1placement3bbaaaa_excluded : Excluded (pack [140] [84, 98, 140, 161, 266, 273] [274] [84, 98, 140, 161, 266, 273] [76] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 1 0 sector1placement3bbaaaaa_excluded sector1placement3bbaaaab_excluded

private theorem sector1placement3bbaaabaaa_excluded : Excluded (pack [161] [98, 140, 266] [274] [84, 98, 140, 161, 266, 273] [76] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 1 1 (.split 3 2 (.split 5 0 (.split 5 1 (.split 5 3 (.split 3 0 (.double 5 6 12 1 15 8 15) (.double 8 11 16 17 16 17 11)) (.double 5 6 13 1 15 17 15)) (.double 6 5 11 1 15 17 15)) (.double 6 5 14 1 15 10 11)) (.double 5 6 8 1 15 17 13)) (.split 3 1 (.split 5 4 (.split 5 3 (.double 5 6 16 1 15 8 12) (.split 3 4 (.double 10 9 12 2 14 17 14) (.double 9 10 12 2 14 17 14))) (.double 5 6 12 1 15 17 15)) (.double 5 6 8 1 15 17 12))) (by decide +kernel)

private theorem sector1placement3bbaaabaab_excluded : Excluded (pack [161] [84] [274] [84, 98, 140, 161, 266, 273] [76] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 3 2 (.split 5 0 (.split 5 1 (.double 7 11 16 17 16 17 11) (.split 5 3 (.split 3 0 (.double 8 12 16 17 16 17 12) (.double 5 6 11 1 15 8 15)) (.double 5 6 16 1 15 8 13))) (.double 9 10 11 2 14 7 14)) (.double 5 6 8 1 15 17 13)) (by decide +kernel)

private theorem sector1placement3bbaaabaa_excluded : Excluded (pack [161] [84, 98, 140, 266] [274] [84, 98, 140, 161, 266, 273] [76] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 1 4 sector1placement3bbaaabaaa_excluded sector1placement3bbaaabaab_excluded

private theorem sector1placement3bbaaabab_excluded : Excluded (pack [161] [161, 273] [274] [84, 98, 140, 161, 266, 273] [76] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 3 0 (.split 5 1 (.split 5 0 (.double 5 6 16 1 15 8 11) (.split 3 3 (.double 10 9 11 2 14 17 14) (.double 9 10 11 2 14 17 14))) (.double 5 6 11 1 15 17 15)) (.double 5 6 8 1 15 17 11)) (by decide +kernel)

private theorem sector1placement3bbaaaba_excluded : Excluded (pack [161] [84, 98, 140, 161, 266, 273] [274] [84, 98, 140, 161, 266, 273] [76] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 1 0 sector1placement3bbaaabaa_excluded sector1placement3bbaaabab_excluded

private theorem sector1placement3bbaaabbaa_excluded : Excluded (pack [273] [98, 140, 266] [274] [84, 98, 140, 161, 266, 273] [76] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 1 1 (.split 3 2 (.split 5 0 (.split 5 1 (.split 5 3 (.split 3 0 (.double 5 6 12 1 15 8 15) (.double 8 11 16 17 16 17 11)) (.double 5 6 13 1 15 17 15)) (.double 6 5 11 1 15 17 15)) (.double 6 5 14 1 15 9 11)) (.double 5 6 8 1 15 17 13)) (.split 3 1 (.split 5 4 (.split 5 3 (.double 5 6 16 1 15 8 12) (.split 3 4 (.double 10 9 12 2 14 17 14) (.double 9 10 12 2 14 17 14))) (.double 5 6 12 1 15 17 15)) (.double 5 6 8 1 15 17 12))) (by decide +kernel)

private theorem sector1placement3bbaaabbab_excluded : Excluded (pack [273] [84] [274] [84, 98, 140, 161, 266, 273] [76] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 3 2 (.split 5 0 (.split 5 1 (.double 7 11 16 17 16 17 11) (.split 5 3 (.split 3 0 (.double 8 12 16 17 16 17 12) (.double 5 6 11 1 15 8 15)) (.double 5 6 16 1 15 8 13))) (.double 10 9 11 2 14 7 14)) (.double 5 6 8 1 15 17 13)) (by decide +kernel)

private theorem sector1placement3bbaaabba_excluded : Excluded (pack [273] [84, 98, 140, 266] [274] [84, 98, 140, 161, 266, 273] [76] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 1 4 sector1placement3bbaaabbaa_excluded sector1placement3bbaaabbab_excluded

private theorem sector1placement3bbaaabbb_excluded : Excluded (pack [273] [161, 273] [274] [84, 98, 140, 161, 266, 273] [76] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 3 0 (.split 5 1 (.split 5 0 (.double 5 6 16 1 15 8 11) (.split 3 3 (.double 10 9 11 2 14 17 14) (.double 9 10 11 2 14 17 14))) (.double 5 6 11 1 15 17 15)) (.double 5 6 8 1 15 17 11)) (by decide +kernel)

private theorem sector1placement3bbaaabb_excluded : Excluded (pack [273] [84, 98, 140, 161, 266, 273] [274] [84, 98, 140, 161, 266, 273] [76] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 1 0 sector1placement3bbaaabba_excluded sector1placement3bbaaabbb_excluded

private theorem sector1placement3bbaaab_excluded : Excluded (pack [161, 273] [84, 98, 140, 161, 266, 273] [274] [84, 98, 140, 161, 266, 273] [76] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 0 4 sector1placement3bbaaaba_excluded sector1placement3bbaaabb_excluded

private theorem sector1placement3bbaaa_excluded : Excluded (pack [140, 161, 273] [84, 98, 140, 161, 266, 273] [274] [84, 98, 140, 161, 266, 273] [76] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 0 0 sector1placement3bbaaaa_excluded sector1placement3bbaaab_excluded

private theorem sector1placement3bbaaba_excluded : Excluded (pack [266] [84, 98, 140, 266] [274] [84, 98, 140, 161, 266, 273] [76] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 1 4 (.split 1 1 (.split 3 0 (.split 5 1 (.split 5 0 (.double 6 5 16 1 15 8 11) (.split 3 3 (.double 10 9 11 2 14 17 14) (.double 9 10 11 2 14 17 14))) (.double 6 5 11 1 15 17 15)) (.double 6 5 8 1 15 17 11)) (.split 3 4 (.split 5 3 (.split 5 4 (.split 3 1 (.double 10 9 16 2 14 7 12) (.double 8 12 16 17 16 17 12)) (.double 5 6 12 1 15 17 15)) (.double 5 6 14 1 15 9 12)) (.double 5 6 9 1 15 17 12))) (.split 3 1 (.split 5 0 (.split 5 1 (.double 7 11 16 17 16 17 11) (.split 5 3 (.double 5 6 14 1 15 9 13) (.split 3 0 (.double 8 13 16 17 16 17 13) (.double 6 5 11 1 15 8 15)))) (.double 10 9 11 2 14 7 14)) (.double 6 5 8 1 15 17 12))) (by decide +kernel)

private theorem sector1placement3bbaabb_excluded : Excluded (pack [266] [161, 273] [274] [84, 98, 140, 161, 266, 273] [76] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 3 3 (.split 5 0 (.split 5 1 (.split 3 0 (.double 10 9 16 2 14 7 11) (.double 8 11 16 17 16 17 11)) (.double 5 6 11 1 15 17 15)) (.double 5 6 14 1 15 9 11)) (.double 5 6 9 1 15 17 11)) (by decide +kernel)

private theorem sector1placement3bbaab_excluded : Excluded (pack [266] [84, 98, 140, 161, 266, 273] [274] [84, 98, 140, 161, 266, 273] [76] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 1 0 sector1placement3bbaaba_excluded sector1placement3bbaabb_excluded

private theorem sector1placement3bbaa_excluded : Excluded (pack [140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [274] [84, 98, 140, 161, 266, 273] [76] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 0 1 sector1placement3bbaaa_excluded sector1placement3bbaab_excluded

private theorem sector1placement3bbab_excluded : Excluded (pack [84, 98] [84, 98, 140, 161, 266, 273] [274] [84, 98, 140, 161, 266, 273] [76] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 7 8 16 17 16 17 8) (by decide +kernel)

private theorem sector1placement3bba_excluded : Excluded (pack [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [274] [84, 98, 140, 161, 266, 273] [76] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 0 6 sector1placement3bbaa_excluded sector1placement3bbab_excluded

private theorem sector1placement3bbbaaaaa_excluded : Excluded (pack [84] [84, 98, 140, 266] [274] [84, 98, 140, 161, 266, 273] [97] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 1 4 (.split 1 1 (.split 3 1 (.split 5 1 (.split 5 0 (.double 6 5 16 1 15 9 11) (.split 5 4 (.double 5 6 13 1 15 17 15) (.split 3 0 (.double 8 10 16 2 14 7 13) (.double 8 10 11 2 14 17 14)))) (.double 6 5 11 1 15 17 15)) (.double 7 8 12 17 12 17 8)) (.split 3 7 (.split 5 3 (.split 5 4 (.split 3 1 (.double 9 12 16 17 16 17 12) (.double 8 10 16 2 14 7 12)) (.double 5 6 12 1 15 17 15)) (.double 5 6 14 1 15 10 12)) (.double 5 6 10 1 15 17 12))) (.split 3 0 (.split 5 0 (.split 5 1 (.double 7 11 16 17 16 17 11) (.split 3 3 (.double 5 6 11 1 15 10 15) (.double 6 5 11 1 15 9 15))) (.double 8 10 11 2 14 7 14)) (.double 7 8 11 17 11 17 8))) (by decide +kernel)

private theorem sector1placement3bbbaaaab_excluded : Excluded (pack [84] [161, 273] [274] [84, 98, 140, 161, 266, 273] [97] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 3 6 (.split 5 0 (.split 5 1 (.split 3 0 (.double 9 11 16 17 16 17 11) (.double 8 10 16 2 14 7 11)) (.double 5 6 11 1 15 17 15)) (.double 5 6 14 1 15 10 11)) (.double 5 6 10 1 15 17 11)) (by decide +kernel)

private theorem sector1placement3bbbaaaa_excluded : Excluded (pack [84] [84, 98, 140, 161, 266, 273] [274] [84, 98, 140, 161, 266, 273] [97] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 1 0 sector1placement3bbbaaaaa_excluded sector1placement3bbbaaaab_excluded

private theorem sector1placement3bbbaaabaa_excluded : Excluded (pack [98] [84, 98, 140, 266] [274] [84, 98, 140, 161, 266, 273] [97] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 1 4 (.split 1 1 (.split 3 1 (.split 5 0 (.split 5 1 (.split 5 3 (.split 3 0 (.double 8 10 13 2 14 17 14) (.double 8 10 16 2 14 7 11)) (.double 5 6 13 1 15 17 15)) (.double 6 5 11 1 15 17 15)) (.double 6 5 14 1 15 10 11)) (.double 7 8 12 17 12 17 8)) (.split 3 4 (.split 5 4 (.split 5 3 (.double 5 6 16 1 15 9 12) (.split 3 1 (.double 10 8 12 2 14 17 14) (.double 8 10 12 2 14 17 14))) (.double 5 6 12 1 15 17 15)) (.double 5 6 9 1 15 17 12))) (.split 3 0 (.split 5 0 (.split 5 1 (.double 7 11 16 17 16 17 11) (.split 3 3 (.double 6 5 11 1 15 10 15) (.double 5 6 11 1 15 9 15))) (.double 8 10 11 2 14 7 14)) (.double 7 8 11 17 11 17 8))) (by decide +kernel)

private theorem sector1placement3bbbaaabab_excluded : Excluded (pack [98] [161, 273] [274] [84, 98, 140, 161, 266, 273] [97] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 3 3 (.split 5 1 (.split 5 0 (.double 5 6 16 1 15 9 11) (.split 3 0 (.double 10 8 11 2 14 17 14) (.double 8 10 11 2 14 17 14))) (.double 5 6 11 1 15 17 15)) (.double 5 6 9 1 15 17 11)) (by decide +kernel)

private theorem sector1placement3bbbaaaba_excluded : Excluded (pack [98] [84, 98, 140, 161, 266, 273] [274] [84, 98, 140, 161, 266, 273] [97] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 1 0 sector1placement3bbbaaabaa_excluded sector1placement3bbbaaabab_excluded

private theorem sector1placement3bbbaaabba_excluded : Excluded (pack [266] [84, 98, 140, 266] [274] [84, 98, 140, 161, 266, 273] [97] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 1 4 (.split 1 1 (.split 3 0 (.split 5 0 (.split 5 1 (.split 3 3 (.double 10 8 16 2 14 7 11) (.double 9 11 16 17 16 17 11)) (.double 6 5 11 1 15 17 15)) (.double 6 5 14 1 15 8 11)) (.double 6 5 8 1 15 17 11)) (.split 3 4 (.split 5 4 (.split 5 3 (.double 5 6 16 1 15 9 12) (.split 3 1 (.double 10 8 12 2 14 17 14) (.double 8 10 12 2 14 17 14))) (.double 5 6 12 1 15 17 15)) (.double 5 6 9 1 15 17 12))) (.split 3 1 (.split 5 0 (.split 5 1 (.double 7 11 16 17 16 17 11) (.split 5 3 (.split 3 0 (.double 8 10 13 2 14 17 14) (.double 6 5 11 1 15 8 15)) (.double 5 6 16 1 15 9 13))) (.double 10 8 11 2 14 7 14)) (.double 6 5 8 1 15 17 12))) (by decide +kernel)

private theorem sector1placement3bbbaaabbb_excluded : Excluded (pack [266] [161, 273] [274] [84, 98, 140, 161, 266, 273] [97] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 3 3 (.split 5 1 (.split 5 0 (.double 5 6 16 1 15 9 11) (.split 3 0 (.double 10 8 11 2 14 17 14) (.double 8 10 11 2 14 17 14))) (.double 5 6 11 1 15 17 15)) (.double 5 6 9 1 15 17 11)) (by decide +kernel)

private theorem sector1placement3bbbaaabb_excluded : Excluded (pack [266] [84, 98, 140, 161, 266, 273] [274] [84, 98, 140, 161, 266, 273] [97] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 1 0 sector1placement3bbbaaabba_excluded sector1placement3bbbaaabbb_excluded

private theorem sector1placement3bbbaaab_excluded : Excluded (pack [98, 266] [84, 98, 140, 161, 266, 273] [274] [84, 98, 140, 161, 266, 273] [97] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 0 3 sector1placement3bbbaaaba_excluded sector1placement3bbbaaabb_excluded

private theorem sector1placement3bbbaaa_excluded : Excluded (pack [84, 98, 266] [84, 98, 140, 161, 266, 273] [274] [84, 98, 140, 161, 266, 273] [97] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 0 1 sector1placement3bbbaaaa_excluded sector1placement3bbbaaab_excluded

private theorem sector1placement3bbbaabaa_excluded : Excluded (pack [273] [98, 140, 266] [274] [84, 98, 140, 161, 266, 273] [97] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 1 1 (.split 3 2 (.split 5 1 (.split 5 0 (.double 6 5 16 1 15 9 11) (.split 5 4 (.double 5 6 13 1 15 17 15) (.split 3 0 (.double 5 6 12 1 15 8 15) (.double 8 10 11 2 14 17 14)))) (.double 6 5 11 1 15 17 15)) (.double 5 6 8 1 15 17 13)) (.split 3 1 (.split 5 3 (.split 5 4 (.split 3 4 (.double 10 8 16 2 14 7 12) (.double 9 12 16 17 16 17 12)) (.double 5 6 12 1 15 17 15)) (.double 5 6 14 1 15 8 12)) (.double 5 6 8 1 15 17 12))) (by decide +kernel)

private theorem sector1placement3bbbaabab_excluded : Excluded (pack [273] [84] [274] [84, 98, 140, 161, 266, 273] [97] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 3 2 (.split 5 0 (.split 5 1 (.double 7 11 16 17 16 17 11) (.split 5 3 (.double 5 6 14 1 15 8 13) (.split 3 0 (.double 8 10 12 2 14 17 14) (.double 5 6 11 1 15 8 15)))) (.double 10 8 11 2 14 7 14)) (.double 5 6 8 1 15 17 13)) (by decide +kernel)

private theorem sector1placement3bbbaaba_excluded : Excluded (pack [273] [84, 98, 140, 266] [274] [84, 98, 140, 161, 266, 273] [97] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 1 4 sector1placement3bbbaabaa_excluded sector1placement3bbbaabab_excluded

private theorem sector1placement3bbbaabb_excluded : Excluded (pack [273] [161, 273] [274] [84, 98, 140, 161, 266, 273] [97] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 3 0 (.split 5 0 (.split 5 1 (.split 3 3 (.double 10 8 16 2 14 7 11) (.double 9 11 16 17 16 17 11)) (.double 5 6 11 1 15 17 15)) (.double 5 6 14 1 15 8 11)) (.double 5 6 8 1 15 17 11)) (by decide +kernel)

private theorem sector1placement3bbbaab_excluded : Excluded (pack [273] [84, 98, 140, 161, 266, 273] [274] [84, 98, 140, 161, 266, 273] [97] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 1 0 sector1placement3bbbaaba_excluded sector1placement3bbbaabb_excluded

private theorem sector1placement3bbbaa_excluded : Excluded (pack [84, 98, 266, 273] [84, 98, 140, 161, 266, 273] [274] [84, 98, 140, 161, 266, 273] [97] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 0 0 sector1placement3bbbaaa_excluded sector1placement3bbbaab_excluded

private theorem sector1placement3bbbab_excluded : Excluded (pack [140, 161] [84, 98, 140, 161, 266, 273] [274] [84, 98, 140, 161, 266, 273] [97] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 7 9 16 17 16 17 9) (by decide +kernel)

private theorem sector1placement3bbba_excluded : Excluded (pack [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [274] [84, 98, 140, 161, 266, 273] [97] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 0 7 sector1placement3bbbaa_excluded sector1placement3bbbab_excluded

private theorem sector1placement3bbbbaaaaa_excluded : Excluded (pack [84] [84, 98, 140, 266] [274] [84, 98, 140, 161, 266, 273] [265] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 1 4 (.split 1 1 (.split 3 1 (.split 5 0 (.split 5 1 (.split 5 3 (.split 3 0 (.double 8 9 13 2 14 17 14) (.double 8 9 16 2 14 7 11)) (.double 5 6 13 1 15 17 15)) (.double 6 5 11 1 15 17 15)) (.double 6 5 14 1 15 9 11)) (.double 7 8 12 17 12 17 8)) (.split 3 7 (.split 5 4 (.split 5 3 (.double 5 6 16 1 15 10 12) (.split 3 1 (.double 9 8 12 2 14 17 14) (.double 8 9 12 2 14 17 14))) (.double 5 6 12 1 15 17 15)) (.double 5 6 10 1 15 17 12))) (.split 3 0 (.split 5 0 (.split 5 1 (.double 7 11 16 17 16 17 11) (.split 3 3 (.double 5 6 11 1 15 10 15) (.double 6 5 11 1 15 9 15))) (.double 8 9 11 2 14 7 14)) (.double 7 8 11 17 11 17 8))) (by decide +kernel)

private theorem sector1placement3bbbbaaaab_excluded : Excluded (pack [84] [161, 273] [274] [84, 98, 140, 161, 266, 273] [265] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 3 6 (.split 5 1 (.split 5 0 (.double 5 6 16 1 15 10 11) (.split 3 0 (.double 9 8 11 2 14 17 14) (.double 8 9 11 2 14 17 14))) (.double 5 6 11 1 15 17 15)) (.double 5 6 10 1 15 17 11)) (by decide +kernel)

private theorem sector1placement3bbbbaaaa_excluded : Excluded (pack [84] [84, 98, 140, 161, 266, 273] [274] [84, 98, 140, 161, 266, 273] [265] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 1 0 sector1placement3bbbbaaaaa_excluded sector1placement3bbbbaaaab_excluded

private theorem sector1placement3bbbbaaaba_excluded : Excluded (pack [140] [84, 98, 140, 266] [274] [84, 98, 140, 161, 266, 273] [265] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 1 4 (.split 1 1 (.split 3 0 (.split 5 0 (.split 5 1 (.split 3 3 (.double 10 11 16 17 16 17 11) (.double 9 8 16 2 14 7 11)) (.double 6 5 11 1 15 17 15)) (.double 6 5 14 1 15 8 11)) (.double 6 5 8 1 15 17 11)) (.split 3 7 (.split 5 4 (.split 5 3 (.double 5 6 16 1 15 10 12) (.split 3 1 (.double 9 8 12 2 14 17 14) (.double 8 9 12 2 14 17 14))) (.double 5 6 12 1 15 17 15)) (.double 5 6 10 1 15 17 12))) (.split 3 1 (.split 5 0 (.split 5 1 (.double 7 11 16 17 16 17 11) (.split 5 3 (.split 3 0 (.double 8 9 13 2 14 17 14) (.double 6 5 11 1 15 8 15)) (.double 5 6 16 1 15 10 13))) (.double 9 8 11 2 14 7 14)) (.double 6 5 8 1 15 17 12))) (by decide +kernel)

private theorem sector1placement3bbbbaaabb_excluded : Excluded (pack [140] [161, 273] [274] [84, 98, 140, 161, 266, 273] [265] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 3 6 (.split 5 1 (.split 5 0 (.double 5 6 16 1 15 10 11) (.split 3 0 (.double 9 8 11 2 14 17 14) (.double 8 9 11 2 14 17 14))) (.double 5 6 11 1 15 17 15)) (.double 5 6 10 1 15 17 11)) (by decide +kernel)

private theorem sector1placement3bbbbaaab_excluded : Excluded (pack [140] [84, 98, 140, 161, 266, 273] [274] [84, 98, 140, 161, 266, 273] [265] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 1 0 sector1placement3bbbbaaaba_excluded sector1placement3bbbbaaabb_excluded

private theorem sector1placement3bbbbaaa_excluded : Excluded (pack [84, 140] [84, 98, 140, 161, 266, 273] [274] [84, 98, 140, 161, 266, 273] [265] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 0 3 sector1placement3bbbbaaaa_excluded sector1placement3bbbbaaab_excluded

private theorem sector1placement3bbbbaaba_excluded : Excluded (pack [98] [84, 98, 140, 266] [274] [84, 98, 140, 161, 266, 273] [265] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 1 4 (.split 1 1 (.split 3 1 (.split 5 1 (.split 5 0 (.double 6 5 16 1 15 10 11) (.split 5 4 (.double 5 6 13 1 15 17 15) (.split 3 0 (.double 8 9 16 2 14 7 13) (.double 8 9 11 2 14 17 14)))) (.double 6 5 11 1 15 17 15)) (.double 7 8 12 17 12 17 8)) (.split 3 4 (.split 5 3 (.split 5 4 (.split 3 1 (.double 10 12 16 17 16 17 12) (.double 8 9 16 2 14 7 12)) (.double 5 6 12 1 15 17 15)) (.double 5 6 14 1 15 9 12)) (.double 5 6 9 1 15 17 12))) (.split 3 0 (.split 5 0 (.split 5 1 (.double 7 11 16 17 16 17 11) (.split 3 3 (.double 6 5 11 1 15 10 15) (.double 5 6 11 1 15 9 15))) (.double 8 9 11 2 14 7 14)) (.double 7 8 11 17 11 17 8))) (by decide +kernel)

private theorem sector1placement3bbbbaabb_excluded : Excluded (pack [98] [161, 273] [274] [84, 98, 140, 161, 266, 273] [265] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 3 3 (.split 5 0 (.split 5 1 (.split 3 0 (.double 10 11 16 17 16 17 11) (.double 8 9 16 2 14 7 11)) (.double 5 6 11 1 15 17 15)) (.double 5 6 14 1 15 9 11)) (.double 5 6 9 1 15 17 11)) (by decide +kernel)

private theorem sector1placement3bbbbaab_excluded : Excluded (pack [98] [84, 98, 140, 161, 266, 273] [274] [84, 98, 140, 161, 266, 273] [265] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 1 0 sector1placement3bbbbaaba_excluded sector1placement3bbbbaabb_excluded

private theorem sector1placement3bbbbaa_excluded : Excluded (pack [84, 98, 140] [84, 98, 140, 161, 266, 273] [274] [84, 98, 140, 161, 266, 273] [265] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 0 1 sector1placement3bbbbaaa_excluded sector1placement3bbbbaab_excluded

private theorem sector1placement3bbbbabaa_excluded : Excluded (pack [161] [98, 140, 266] [274] [84, 98, 140, 161, 266, 273] [265] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 1 1 (.split 3 2 (.split 5 1 (.split 5 0 (.double 6 5 16 1 15 10 11) (.split 5 4 (.double 5 6 13 1 15 17 15) (.split 3 0 (.double 5 6 12 1 15 8 15) (.double 8 9 11 2 14 17 14)))) (.double 6 5 11 1 15 17 15)) (.double 5 6 8 1 15 17 13)) (.split 3 1 (.split 5 3 (.split 5 4 (.split 3 4 (.double 10 12 16 17 16 17 12) (.double 9 8 16 2 14 7 12)) (.double 5 6 12 1 15 17 15)) (.double 5 6 14 1 15 8 12)) (.double 5 6 8 1 15 17 12))) (by decide +kernel)

private theorem sector1placement3bbbbabab_excluded : Excluded (pack [161] [84] [274] [84, 98, 140, 161, 266, 273] [265] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 3 2 (.split 5 0 (.split 5 1 (.double 7 11 16 17 16 17 11) (.split 5 3 (.double 5 6 14 1 15 8 13) (.split 3 0 (.double 8 9 12 2 14 17 14) (.double 5 6 11 1 15 8 15)))) (.double 9 8 11 2 14 7 14)) (.double 5 6 8 1 15 17 13)) (by decide +kernel)

private theorem sector1placement3bbbbaba_excluded : Excluded (pack [161] [84, 98, 140, 266] [274] [84, 98, 140, 161, 266, 273] [265] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 1 4 sector1placement3bbbbabaa_excluded sector1placement3bbbbabab_excluded

private theorem sector1placement3bbbbabb_excluded : Excluded (pack [161] [161, 273] [274] [84, 98, 140, 161, 266, 273] [265] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .split 3 0 (.split 5 0 (.split 5 1 (.split 3 3 (.double 10 11 16 17 16 17 11) (.double 9 8 16 2 14 7 11)) (.double 5 6 11 1 15 17 15)) (.double 5 6 14 1 15 8 11)) (.double 5 6 8 1 15 17 11)) (by decide +kernel)

private theorem sector1placement3bbbbab_excluded : Excluded (pack [161] [84, 98, 140, 161, 266, 273] [274] [84, 98, 140, 161, 266, 273] [265] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 1 0 sector1placement3bbbbaba_excluded sector1placement3bbbbabb_excluded

private theorem sector1placement3bbbba_excluded : Excluded (pack [84, 98, 140, 161] [84, 98, 140, 161, 266, 273] [274] [84, 98, 140, 161, 266, 273] [265] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 0 0 sector1placement3bbbbaa_excluded sector1placement3bbbbab_excluded

private theorem sector1placement3bbbbb_excluded : Excluded (pack [266, 273] [84, 98, 140, 161, 266, 273] [274] [84, 98, 140, 161, 266, 273] [265] [84, 98, 140, 161, 266, 273]) :=
  verify_sound (cert := .double 7 10 16 17 16 17 10) (by decide +kernel)

private theorem sector1placement3bbbb_excluded : Excluded (pack [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [274] [84, 98, 140, 161, 266, 273] [265] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 0 8 sector1placement3bbbba_excluded sector1placement3bbbbb_excluded

private theorem sector1placement3bbb_excluded : Excluded (pack [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [274] [84, 98, 140, 161, 266, 273] [97, 265] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 3 sector1placement3bbba_excluded sector1placement3bbbb_excluded

private theorem sector1placement3bb_excluded : Excluded (pack [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [274] [84, 98, 140, 161, 266, 273] [76, 97, 265] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 4 0 sector1placement3bba_excluded sector1placement3bbb_excluded

private theorem sector1placement3b_excluded : Excluded (pack [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [162, 274] [84, 98, 140, 161, 266, 273] [76, 97, 265] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 4 sector1placement3ba_excluded sector1placement3bb_excluded

private theorem sector1placement3_excluded : Excluded (pack [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [148, 162, 274] [84, 98, 140, 161, 266, 273] [76, 97, 265] [84, 98, 140, 161, 266, 273]) :=
  split_excludes 2 1 sector1placement3a_excluded sector1placement3b_excluded

private theorem sector1placement3_result : Excluded (placementChoices sector1placement3) := by
  have hc : placementChoices sector1placement3 = (pack [84, 98, 140, 161, 266, 273] [84, 98, 140, 161, 266, 273] [148, 162, 274] [84, 98, 140, 161, 266, 273] [76, 97, 265] [84, 98, 140, 161, 266, 273]) := by
    funext k
    fin_cases k <;> cbv
  rw [hc]
  exact sector1placement3_excluded

theorem sector1_excluded {p : List PlacedArc} (hp : p ∈ place (sector 1)) :
    Excluded (placementChoices p) := by
  have enum : place (sector 1) = [sector1placement0, sector1placement1, sector1placement2, sector1placement3] := by decide +kernel
  rw [enum] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact sector1placement0_result
  · exact sector1placement1_result
  · exact sector1placement2_result
  · exact sector1placement3_result

end DegreeFour
