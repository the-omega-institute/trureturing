/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderSeven/EightOrder7Terminal8Part1
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderSeven/EightOrder7Terminal8Part1
   mirror-E: none(waiver:deficit-eight-mathematical-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.paper_deficit_eight; instance=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderSeven/EightOrder7Terminal8Part1.terminal8_16
   digest: Eligible graph isomorphism class coverage at order seven and edge count 8. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.TerminalChecks

namespace AndresRezan.ConnectedCensus.EightOrder7

private def rep8_16 : Labels 7 := [(0, 3), (0, 6), (1, 2), (1, 6), (2, 5), (3, 5), (4, 5), (4, 6)]

private def rep8_17 : Labels 7 := [(0, 1), (0, 2), (1, 6), (2, 5), (3, 5), (3, 6), (4, 5), (4, 6)]

private def rep8_18 : Labels 7 := [(0, 6), (1, 4), (1, 5), (2, 3), (2, 5), (3, 6), (4, 6), (5, 6)]

private def rep8_19 : Labels 7 := [(0, 4), (1, 4), (1, 6), (2, 4), (2, 5), (3, 5), (3, 6), (5, 6)]

private def rep8_20 : Labels 7 := [(0, 4), (1, 2), (1, 5), (2, 6), (3, 4), (3, 5), (4, 6), (5, 6)]

private def rep8_21 : Labels 7 := [(0, 6), (1, 2), (1, 3), (2, 5), (3, 6), (4, 5), (4, 6), (5, 6)]

private def rep8_22 : Labels 7 := [(0, 4), (1, 2), (1, 3), (2, 6), (3, 5), (4, 5), (4, 6), (5, 6)]

private def rep8_23 : Labels 7 := [(0, 4), (1, 2), (1, 6), (2, 5), (3, 5), (3, 6), (4, 5), (4, 6)]

private def rep8_24 : Labels 7 := [(0, 1), (1, 6), (2, 3), (2, 5), (3, 6), (4, 5), (4, 6), (5, 6)]

private def rep8_25 : Labels 7 := [(0, 1), (1, 4), (2, 3), (2, 6), (3, 5), (4, 5), (4, 6), (5, 6)]

private def rep8_26 : Labels 7 := [(0, 4), (0, 5), (1, 2), (1, 3), (2, 6), (3, 6), (4, 6), (5, 6)]

private def rep8_27 : Labels 7 := [(0, 4), (1, 4), (1, 5), (2, 5), (2, 6), (3, 5), (3, 6), (4, 6)]

private def rep8_28 : Labels 7 := [(0, 5), (1, 2), (1, 3), (2, 6), (3, 6), (4, 5), (4, 6), (5, 6)]

private def rep8_29 : Labels 7 := [(0, 1), (1, 6), (2, 4), (2, 5), (3, 4), (3, 5), (4, 6), (5, 6)]

private def rep8_30 : Labels 7 := [(0, 1), (1, 2), (2, 6), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)]

private def rep8_31 : Labels 7 := [(0, 4), (1, 6), (2, 4), (2, 5), (3, 5), (3, 6), (4, 6), (5, 6)]

def terminal8_16In : List (Labels 7) := [rep8_16, rep8_17, rep8_18, rep8_19, rep8_20, rep8_21, rep8_22, rep8_23, rep8_24, rep8_25, rep8_26, rep8_27, rep8_28, rep8_29, rep8_30, rep8_31]

def terminal8_16Out : List (Labels 7) := [rep8_16, rep8_17, rep8_26]

theorem terminal8_16 : TerminalCovers 8 terminal8_16In terminal8_16Out := by
  have checked : terminal8_16In.filter (usableFast 8) = terminal8_16Out := by
    have usable8_16 : usableFast 8 rep8_16 = true :=
      usable_of_connected rep8_16 (connected_of_spanning rep8_16 0 [(0, 3), (0, 6), (3, 5), (6, 1), (6, 4), (5, 2)] (by decide +kernel)) (by decide +kernel) (localFast_of_witness rep8_16 [2, 3, 0, 1, 4, 6, 5] (by decide +kernel))
    have usable8_17 : usableFast 8 rep8_17 = true :=
      usable_of_connected rep8_17 (connected_of_spanning rep8_17 0 [(0, 1), (0, 2), (1, 6), (2, 5), (6, 3), (6, 4)] (by decide +kernel)) (by decide +kernel) (localFast_of_witness rep8_17 [0, 2, 1, 3, 4, 6, 5] (by decide +kernel))
    have usable8_18 : usableFast 8 rep8_18 = false :=
      unusable_of_nonlocal rep8_18 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
    have usable8_19 : usableFast 8 rep8_19 = false :=
      unusable_of_nonlocal rep8_19 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
    have usable8_20 : usableFast 8 rep8_20 = false :=
      unusable_of_nonlocal rep8_20 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
    have usable8_21 : usableFast 8 rep8_21 = false :=
      unusable_of_nonlocal rep8_21 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
    have usable8_22 : usableFast 8 rep8_22 = false :=
      unusable_of_nonlocal rep8_22 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
    have usable8_23 : usableFast 8 rep8_23 = false :=
      unusable_of_nonlocal rep8_23 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
    have usable8_24 : usableFast 8 rep8_24 = false :=
      unusable_of_nonlocal rep8_24 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
    have usable8_25 : usableFast 8 rep8_25 = false :=
      unusable_of_nonlocal rep8_25 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
    have usable8_26 : usableFast 8 rep8_26 = true :=
      usable_of_connected rep8_26 (connected_of_spanning rep8_26 0 [(0, 4), (0, 5), (4, 6), (6, 2), (6, 3), (2, 1)] (by decide +kernel)) (by decide +kernel) (localFast_of_witness rep8_26 [0, 1, 3, 2, 5, 4, 6] (by decide +kernel))
    have usable8_27 : usableFast 8 rep8_27 = false :=
      unusable_of_nonlocal rep8_27 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
    have usable8_28 : usableFast 8 rep8_28 = false :=
      unusable_of_nonlocal rep8_28 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
    have usable8_29 : usableFast 8 rep8_29 = false :=
      unusable_of_nonlocal rep8_29 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
    have usable8_30 : usableFast 8 rep8_30 = false :=
      unusable_of_nonlocal rep8_30 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
    have usable8_31 : usableFast 8 rep8_31 = false :=
      unusable_of_nonlocal rep8_31 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
    simp [terminal8_16In, terminal8_16Out, usable8_16, usable8_17, usable8_18, usable8_19, usable8_20, usable8_21, usable8_22, usable8_23, usable8_24, usable8_25, usable8_26, usable8_27, usable8_28, usable8_29, usable8_30, usable8_31]
  rw [← checked]
  exact terminalCovers_filter terminal8_16In

end AndresRezan.ConnectedCensus.EightOrder7
