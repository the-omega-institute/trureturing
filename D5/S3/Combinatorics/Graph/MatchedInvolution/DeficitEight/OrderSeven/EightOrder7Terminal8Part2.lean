/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderSeven/EightOrder7Terminal8Part2
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderSeven/EightOrder7Terminal8Part2
   mirror-E: none(waiver:deficit-eight-mathematical-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.paper_deficit_eight; instance=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderSeven/EightOrder7Terminal8Part2.terminal8_32
   digest: Eligible graph isomorphism class coverage at order seven and edge count 8. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.TerminalChecks

namespace AndresRezan.ConnectedCensus.EightOrder7

private def rep8_32 : Labels 7 := [(0, 4), (1, 6), (2, 3), (2, 5), (3, 6), (4, 5), (4, 6), (5, 6)]

private def rep8_33 : Labels 7 := [(0, 4), (1, 3), (2, 5), (2, 6), (3, 5), (3, 6), (4, 5), (4, 6)]

private def rep8_34 : Labels 7 := [(0, 3), (1, 4), (2, 3), (2, 5), (3, 6), (4, 5), (4, 6), (5, 6)]

private def rep8_35 : Labels 7 := [(0, 2), (1, 4), (2, 6), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)]

private def rep8_36 : Labels 7 := [(0, 2), (1, 6), (2, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)]

private def rep8_37 : Labels 7 := [(0, 5), (1, 4), (2, 5), (2, 6), (3, 4), (3, 6), (4, 6), (5, 6)]

private def rep8_38 : Labels 7 := [(0, 2), (1, 3), (2, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)]

private def rep8_39 : Labels 7 := [(0, 6), (1, 2), (1, 5), (2, 6), (3, 5), (3, 6), (4, 5), (4, 6)]

private def rep8_40 : Labels 7 := [(0, 6), (1, 2), (1, 3), (2, 6), (3, 6), (4, 5), (4, 6), (5, 6)]

private def rep8_41 : Labels 7 := [(0, 1), (1, 6), (2, 5), (2, 6), (3, 5), (3, 6), (4, 5), (4, 6)]

private def rep8_42 : Labels 7 := [(0, 4), (1, 6), (2, 5), (2, 6), (3, 5), (3, 6), (4, 5), (4, 6)]

private def rep8_43 : Labels 7 := [(0, 2), (1, 6), (2, 6), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)]

private def rep8_44 : Labels 7 := [(0, 4), (1, 6), (2, 4), (2, 6), (3, 5), (3, 6), (4, 5), (5, 6)]

private def rep8_45 : Labels 7 := [(0, 6), (1, 5), (2, 3), (2, 6), (3, 5), (4, 5), (4, 6), (5, 6)]

private def rep8_46 : Labels 7 := [(0, 5), (1, 2), (1, 6), (2, 6), (3, 5), (3, 6), (4, 5), (4, 6)]

private def rep8_47 : Labels 7 := [(0, 5), (1, 6), (2, 3), (2, 6), (3, 6), (4, 5), (4, 6), (5, 6)]

def terminal8_32In : List (Labels 7) := [rep8_32, rep8_33, rep8_34, rep8_35, rep8_36, rep8_37, rep8_38, rep8_39, rep8_40, rep8_41, rep8_42, rep8_43, rep8_44, rep8_45, rep8_46, rep8_47]

def terminal8_32Out : List (Labels 7) := [rep8_33, rep8_37]

theorem terminal8_32 : TerminalCovers 8 terminal8_32In terminal8_32Out := by
  have checked : terminal8_32In.filter (usableFast 8) = terminal8_32Out := by
    have usable8_32 : usableFast 8 rep8_32 = false :=
      unusable_of_nonlocal rep8_32 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
    have usable8_33 : usableFast 8 rep8_33 = true :=
      usable_of_connected rep8_33 (connected_of_spanning rep8_33 0 [(0, 4), (4, 5), (4, 6), (5, 2), (5, 3), (3, 1)] (by decide +kernel)) (by decide +kernel) (localFast_of_witness rep8_33 [1, 0, 2, 4, 3, 6, 5] (by decide +kernel))
    have usable8_34 : usableFast 8 rep8_34 = false :=
      unusable_of_nonlocal rep8_34 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
    have usable8_35 : usableFast 8 rep8_35 = false :=
      unusable_of_nonlocal rep8_35 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
    have usable8_36 : usableFast 8 rep8_36 = false :=
      unusable_of_nonlocal rep8_36 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
    have usable8_37 : usableFast 8 rep8_37 = true :=
      usable_of_connected rep8_37 (connected_of_spanning rep8_37 0 [(0, 5), (5, 2), (5, 6), (6, 3), (6, 4), (4, 1)] (by decide +kernel)) (by decide +kernel) (localFast_of_witness rep8_37 [1, 0, 3, 2, 5, 4, 6] (by decide +kernel))
    have usable8_38 : usableFast 8 rep8_38 = false :=
      unusable_of_nonlocal rep8_38 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
    have usable8_39 : usableFast 8 rep8_39 = false :=
      unusable_of_nonlocal rep8_39 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
    have usable8_40 : usableFast 8 rep8_40 = false :=
      unusable_of_nonlocal rep8_40 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
    have usable8_41 : usableFast 8 rep8_41 = false :=
      unusable_of_nonlocal rep8_41 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
    have usable8_42 : usableFast 8 rep8_42 = false :=
      unusable_of_nonlocal rep8_42 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
    have usable8_43 : usableFast 8 rep8_43 = false :=
      unusable_of_nonlocal rep8_43 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
    have usable8_44 : usableFast 8 rep8_44 = false :=
      unusable_of_nonlocal rep8_44 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
    have usable8_45 : usableFast 8 rep8_45 = false :=
      unusable_of_nonlocal rep8_45 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
    have usable8_46 : usableFast 8 rep8_46 = false :=
      unusable_of_nonlocal rep8_46 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
    have usable8_47 : usableFast 8 rep8_47 = false :=
      unusable_of_nonlocal rep8_47 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
    simp [terminal8_32In, terminal8_32Out, usable8_32, usable8_33, usable8_34, usable8_35, usable8_36, usable8_37, usable8_38, usable8_39, usable8_40, usable8_41, usable8_42, usable8_43, usable8_44, usable8_45, usable8_46, usable8_47]
  rw [← checked]
  exact terminalCovers_filter terminal8_32In

end AndresRezan.ConnectedCensus.EightOrder7
