/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderSeven/EightOrder7Terminal8Part0
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderSeven/EightOrder7Terminal8Part0
   mirror-E: none(waiver:deficit-eight-mathematical-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.paper_deficit_eight; instance=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderSeven/EightOrder7Terminal8Part0.terminal8_0
   digest: Eligible graph isomorphism class coverage at order seven and edge count 8. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.TerminalChecks

namespace AndresRezan.ConnectedCensus.EightOrder7

private def rep8_0 : Labels 7 := [(0, 1), (0, 2), (1, 2), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)]

private def rep8_1 : Labels 7 := [(0, 1), (0, 2), (1, 5), (2, 5), (3, 4), (3, 6), (4, 6), (5, 6)]

private def rep8_2 : Labels 7 := [(0, 1), (0, 6), (1, 6), (2, 3), (2, 5), (3, 5), (4, 5), (4, 6)]

private def rep8_3 : Labels 7 := [(0, 4), (1, 2), (1, 5), (2, 5), (3, 4), (3, 6), (4, 6), (5, 6)]

private def rep8_4 : Labels 7 := [(0, 6), (1, 2), (1, 5), (2, 5), (3, 4), (3, 6), (4, 6), (5, 6)]

private def rep8_5 : Labels 7 := [(0, 1), (0, 3), (1, 2), (2, 6), (3, 5), (4, 5), (4, 6), (5, 6)]

private def rep8_6 : Labels 7 := [(0, 1), (0, 3), (1, 2), (2, 6), (3, 6), (4, 5), (4, 6), (5, 6)]

private def rep8_7 : Labels 7 := [(0, 4), (1, 2), (1, 4), (2, 5), (3, 5), (3, 6), (4, 6), (5, 6)]

private def rep8_8 : Labels 7 := [(0, 5), (1, 2), (1, 5), (2, 6), (3, 4), (3, 6), (4, 6), (5, 6)]

private def rep8_9 : Labels 7 := [(0, 1), (1, 4), (2, 4), (2, 5), (3, 5), (3, 6), (4, 6), (5, 6)]

private def rep8_10 : Labels 7 := [(0, 1), (1, 5), (2, 3), (2, 6), (3, 6), (4, 5), (4, 6), (5, 6)]

private def rep8_11 : Labels 7 := [(0, 1), (1, 2), (2, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)]

private def rep8_12 : Labels 7 := [(0, 4), (1, 3), (2, 5), (2, 6), (3, 4), (3, 6), (4, 5), (5, 6)]

private def rep8_13 : Labels 7 := [(0, 5), (1, 4), (2, 3), (2, 6), (3, 6), (4, 5), (4, 6), (5, 6)]

private def rep8_14 : Labels 7 := [(0, 2), (1, 6), (2, 6), (3, 4), (3, 5), (4, 5), (4, 6), (5, 6)]

private def rep8_15 : Labels 7 := [(0, 1), (0, 2), (1, 6), (2, 5), (3, 4), (3, 6), (4, 5), (5, 6)]

def terminal8_0In : List (Labels 7) := [rep8_0, rep8_1, rep8_2, rep8_3, rep8_4, rep8_5, rep8_6, rep8_7, rep8_8, rep8_9, rep8_10, rep8_11, rep8_12, rep8_13, rep8_14, rep8_15]

def terminal8_0Out : List (Labels 7) := [rep8_2]

theorem terminal8_0 : TerminalCovers 8 terminal8_0In terminal8_0Out := by
  have checked : terminal8_0In.filter (usableFast 8) = terminal8_0Out := by
    have usable8_0 : usableFast 8 rep8_0 = false :=
      unusable_of_disconnected rep8_0 (disconnected_of_edge_cut rep8_0 [0, 1, 2] 0 3 (by decide +kernel) (by decide +kernel) (by decide +kernel))
    have usable8_1 : usableFast 8 rep8_1 = false :=
      unusable_of_nonlocal rep8_1 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
    have usable8_2 : usableFast 8 rep8_2 = true :=
      usable_of_connected rep8_2 (connected_of_spanning rep8_2 0 [(0, 1), (0, 6), (6, 4), (4, 5), (5, 2), (5, 3)] (by decide +kernel)) (by decide +kernel) (localFast_of_witness rep8_2 [2, 3, 0, 1, 4, 6, 5] (by decide +kernel))
    have usable8_3 : usableFast 8 rep8_3 = false :=
      unusable_of_nonlocal rep8_3 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
    have usable8_4 : usableFast 8 rep8_4 = false :=
      unusable_of_nonlocal rep8_4 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
    have usable8_5 : usableFast 8 rep8_5 = false :=
      unusable_of_nonlocal rep8_5 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
    have usable8_6 : usableFast 8 rep8_6 = false :=
      unusable_of_nonlocal rep8_6 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
    have usable8_7 : usableFast 8 rep8_7 = false :=
      unusable_of_nonlocal rep8_7 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
    have usable8_8 : usableFast 8 rep8_8 = false :=
      unusable_of_nonlocal rep8_8 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
    have usable8_9 : usableFast 8 rep8_9 = false :=
      unusable_of_nonlocal rep8_9 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
    have usable8_10 : usableFast 8 rep8_10 = false :=
      unusable_of_nonlocal rep8_10 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
    have usable8_11 : usableFast 8 rep8_11 = false :=
      unusable_of_nonlocal rep8_11 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
    have usable8_12 : usableFast 8 rep8_12 = false :=
      unusable_of_nonlocal rep8_12 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
    have usable8_13 : usableFast 8 rep8_13 = false :=
      unusable_of_nonlocal rep8_13 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
    have usable8_14 : usableFast 8 rep8_14 = false :=
      unusable_of_nonlocal rep8_14 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
    have usable8_15 : usableFast 8 rep8_15 = false :=
      unusable_of_nonlocal rep8_15 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
    simp [terminal8_0In, terminal8_0Out, usable8_0, usable8_1, usable8_2, usable8_3, usable8_4, usable8_5, usable8_6, usable8_7, usable8_8, usable8_9, usable8_10, usable8_11, usable8_12, usable8_13, usable8_14, usable8_15]
  rw [← checked]
  exact terminalCovers_filter terminal8_0In

end AndresRezan.ConnectedCensus.EightOrder7
