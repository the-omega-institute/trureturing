/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderSeven/EightOrder7Terminal8Part3
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderSeven/EightOrder7Terminal8Part3
   mirror-E: none(waiver:deficit-eight-mathematical-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.paper_deficit_eight; instance=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderSeven/EightOrder7Terminal8Part3.terminal8_48
   digest: Eligible graph isomorphism class coverage at order seven and edge count 8. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.TerminalChecks

namespace AndresRezan.ConnectedCensus.EightOrder7

private def rep8_48 : Labels 7 := [(0, 2), (1, 5), (2, 6), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)]

private def rep8_49 : Labels 7 := [(0, 4), (1, 3), (2, 6), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)]

private def rep8_50 : Labels 7 := [(0, 4), (1, 6), (2, 5), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)]

private def rep8_51 : Labels 7 := [(0, 6), (1, 6), (2, 4), (2, 5), (3, 4), (3, 5), (4, 6), (5, 6)]

private def rep8_52 : Labels 7 := [(0, 4), (1, 4), (2, 5), (2, 6), (3, 5), (3, 6), (4, 6), (5, 6)]

private def rep8_53 : Labels 7 := [(0, 3), (1, 3), (2, 4), (2, 5), (3, 6), (4, 5), (4, 6), (5, 6)]

private def rep8_54 : Labels 7 := [(0, 6), (1, 6), (2, 3), (2, 5), (3, 4), (4, 5), (4, 6), (5, 6)]

private def rep8_55 : Labels 7 := [(0, 2), (1, 2), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)]

private def rep8_56 : Labels 7 := [(0, 6), (1, 6), (2, 4), (2, 5), (3, 4), (3, 6), (4, 5), (5, 6)]

private def rep8_57 : Labels 7 := [(0, 5), (1, 5), (2, 3), (2, 6), (3, 6), (4, 5), (4, 6), (5, 6)]

private def rep8_58 : Labels 7 := [(0, 6), (1, 6), (2, 3), (2, 5), (3, 6), (4, 5), (4, 6), (5, 6)]

private def rep8_59 : Labels 7 := [(0, 3), (1, 6), (2, 6), (3, 4), (3, 5), (4, 5), (4, 6), (5, 6)]

private def rep8_60 : Labels 7 := [(0, 5), (1, 5), (2, 6), (3, 4), (3, 6), (4, 5), (4, 6), (5, 6)]

private def rep8_61 : Labels 7 := [(0, 4), (1, 6), (2, 6), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)]

private def rep8_62 : Labels 7 := [(0, 1), (1, 6), (2, 5), (2, 6), (3, 4), (3, 6), (4, 6), (5, 6)]

private def rep8_63 : Labels 7 := [(0, 1), (2, 3), (2, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)]

def terminal8_48In : List (Labels 7) := [rep8_48, rep8_49, rep8_50, rep8_51, rep8_52, rep8_53, rep8_54, rep8_55, rep8_56, rep8_57, rep8_58, rep8_59, rep8_60, rep8_61, rep8_62, rep8_63]

def terminal8_48Out : List (Labels 7) := [rep8_51]

theorem terminal8_48 : TerminalCovers 8 terminal8_48In terminal8_48Out := by
  have checked : terminal8_48In.filter (usableFast 8) = terminal8_48Out := by
    have usable8_48 : usableFast 8 rep8_48 = false :=
      unusable_of_nonlocal rep8_48 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
    have usable8_49 : usableFast 8 rep8_49 = false :=
      unusable_of_nonlocal rep8_49 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
    have usable8_50 : usableFast 8 rep8_50 = false :=
      unusable_of_nonlocal rep8_50 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
    have usable8_51 : usableFast 8 rep8_51 = true :=
      usable_of_connected rep8_51 (connected_of_spanning rep8_51 0 [(0, 6), (6, 1), (6, 4), (6, 5), (4, 2), (4, 3)] (by decide +kernel)) (by decide +kernel) (localFast_of_witness rep8_51 [1, 0, 2, 3, 5, 4, 6] (by decide +kernel))
    have usable8_52 : usableFast 8 rep8_52 = false :=
      unusable_of_nonlocal rep8_52 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
    have usable8_53 : usableFast 8 rep8_53 = false :=
      unusable_of_nonlocal rep8_53 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
    have usable8_54 : usableFast 8 rep8_54 = false :=
      unusable_of_nonlocal rep8_54 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
    have usable8_55 : usableFast 8 rep8_55 = false :=
      unusable_of_disconnected rep8_55 (disconnected_of_edge_cut rep8_55 [0, 1, 2] 0 3 (by decide +kernel) (by decide +kernel) (by decide +kernel))
    have usable8_56 : usableFast 8 rep8_56 = false :=
      unusable_of_nonlocal rep8_56 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
    have usable8_57 : usableFast 8 rep8_57 = false :=
      unusable_of_nonlocal rep8_57 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
    have usable8_58 : usableFast 8 rep8_58 = false :=
      unusable_of_nonlocal rep8_58 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
    have usable8_59 : usableFast 8 rep8_59 = false :=
      unusable_of_nonlocal rep8_59 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
    have usable8_60 : usableFast 8 rep8_60 = false :=
      unusable_of_nonlocal rep8_60 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
    have usable8_61 : usableFast 8 rep8_61 = false :=
      unusable_of_nonlocal rep8_61 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
    have usable8_62 : usableFast 8 rep8_62 = false :=
      unusable_of_nonlocal rep8_62 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
    have usable8_63 : usableFast 8 rep8_63 = false :=
      unusable_of_disconnected rep8_63 (disconnected_of_edge_cut rep8_63 [0, 1] 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel))
    simp [terminal8_48In, terminal8_48Out, usable8_48, usable8_49, usable8_50, usable8_51, usable8_52, usable8_53, usable8_54, usable8_55, usable8_56, usable8_57, usable8_58, usable8_59, usable8_60, usable8_61, usable8_62, usable8_63]
  rw [← checked]
  exact terminalCovers_filter terminal8_48In

end AndresRezan.ConnectedCensus.EightOrder7
