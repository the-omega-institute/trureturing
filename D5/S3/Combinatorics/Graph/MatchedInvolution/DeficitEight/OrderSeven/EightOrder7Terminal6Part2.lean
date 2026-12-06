/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderSeven/EightOrder7Terminal6Part2
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderSeven/EightOrder7Terminal6Part2
   mirror-E: none(waiver:deficit-eight-mathematical-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.paper_deficit_eight; instance=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderSeven/EightOrder7Terminal6Part2.terminal6_32
   digest: Eligible graph isomorphism class coverage at order seven and edge count 6. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.TerminalChecks

namespace AndresRezan.ConnectedCensus.EightOrder7

private def rep6_32 : Labels 7 := [(0, 5), (1, 6), (2, 6), (3, 6), (4, 6), (5, 6)]

private def rep6_33 : Labels 7 := [(1, 6), (2, 6), (3, 6), (4, 5), (4, 6), (5, 6)]

private def rep6_34 : Labels 7 := [(2, 3), (2, 6), (3, 5), (4, 5), (4, 6), (5, 6)]

private def rep6_35 : Labels 7 := [(2, 5), (2, 6), (3, 5), (3, 6), (4, 5), (4, 6)]

private def rep6_36 : Labels 7 := [(2, 6), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)]

private def rep6_37 : Labels 7 := [(2, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)]

private def rep6_38 : Labels 7 := [(2, 5), (2, 6), (3, 4), (3, 6), (4, 6), (5, 6)]

private def rep6_39 : Labels 7 := [(3, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)]

private def rep6_40 : Labels 7 := [(0, 6), (1, 6), (2, 6), (3, 6), (4, 6), (5, 6)]

def terminal6_32In : List (Labels 7) := [rep6_32, rep6_33, rep6_34, rep6_35, rep6_36, rep6_37, rep6_38, rep6_39, rep6_40]

def terminal6_32Out : List (Labels 7) := [rep6_40]

theorem terminal6_32 : TerminalCovers 8 terminal6_32In terminal6_32Out := by
  have checked : terminal6_32In.filter (usableFast 8) = terminal6_32Out := by
    have usable6_32 : usableFast 8 rep6_32 = false :=
      unusable_of_nonlocal rep6_32 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
    have usable6_33 : usableFast 8 rep6_33 = false :=
      unusable_of_disconnected rep6_33 (disconnected_of_edge_cut rep6_33 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel))
    have usable6_34 : usableFast 8 rep6_34 = false :=
      unusable_of_disconnected rep6_34 (disconnected_of_edge_cut rep6_34 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel))
    have usable6_35 : usableFast 8 rep6_35 = false :=
      unusable_of_disconnected rep6_35 (disconnected_of_edge_cut rep6_35 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel))
    have usable6_36 : usableFast 8 rep6_36 = false :=
      unusable_of_disconnected rep6_36 (disconnected_of_edge_cut rep6_36 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel))
    have usable6_37 : usableFast 8 rep6_37 = false :=
      unusable_of_disconnected rep6_37 (disconnected_of_edge_cut rep6_37 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel))
    have usable6_38 : usableFast 8 rep6_38 = false :=
      unusable_of_disconnected rep6_38 (disconnected_of_edge_cut rep6_38 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel))
    have usable6_39 : usableFast 8 rep6_39 = false :=
      unusable_of_disconnected rep6_39 (disconnected_of_edge_cut rep6_39 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel))
    have usable6_40 : usableFast 8 rep6_40 = true :=
      usable_of_connected rep6_40 (connected_of_spanning rep6_40 0 [(0, 6), (6, 1), (6, 2), (6, 3), (6, 4), (6, 5)] (by decide +kernel)) (by decide +kernel) (localFast_of_witness rep6_40 [1, 0, 3, 2, 5, 4, 6] (by decide +kernel))
    simp [terminal6_32In, terminal6_32Out, usable6_32, usable6_33, usable6_34, usable6_35, usable6_36, usable6_37, usable6_38, usable6_39, usable6_40]
  rw [← checked]
  exact terminalCovers_filter terminal6_32In

end AndresRezan.ConnectedCensus.EightOrder7
