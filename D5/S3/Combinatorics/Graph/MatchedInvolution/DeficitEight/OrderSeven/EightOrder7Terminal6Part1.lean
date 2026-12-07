/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderSeven/EightOrder7Terminal6Part1
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderSeven/EightOrder7Terminal6Part1
   mirror-E: none(waiver:deficit-eight-mathematical-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.paper_deficit_eight; instance=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderSeven/EightOrder7Terminal6Part1.terminal6_16
   digest: Eligible graph isomorphism class coverage at order seven and edge count 6. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.TerminalChecks

namespace AndresRezan.ConnectedCensus.EightOrder7

private def rep6_16 : Labels 7 := [(1, 2), (2, 3), (3, 6), (4, 5), (4, 6), (5, 6)]

private def rep6_17 : Labels 7 := [(1, 2), (2, 6), (3, 4), (3, 5), (4, 6), (5, 6)]

private def rep6_18 : Labels 7 := [(1, 6), (2, 5), (3, 4), (3, 6), (4, 5), (5, 6)]

private def rep6_19 : Labels 7 := [(1, 3), (2, 5), (3, 6), (4, 5), (4, 6), (5, 6)]

private def rep6_20 : Labels 7 := [(1, 3), (2, 6), (3, 6), (4, 5), (4, 6), (5, 6)]

private def rep6_21 : Labels 7 := [(1, 6), (2, 5), (3, 4), (4, 5), (4, 6), (5, 6)]

private def rep6_22 : Labels 7 := [(1, 2), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)]

private def rep6_23 : Labels 7 := [(0, 6), (1, 6), (2, 6), (3, 4), (3, 5), (4, 5)]

private def rep6_24 : Labels 7 := [(0, 4), (1, 6), (2, 6), (3, 6), (4, 5), (5, 6)]

private def rep6_25 : Labels 7 := [(0, 6), (1, 6), (2, 5), (3, 5), (4, 5), (4, 6)]

private def rep6_26 : Labels 7 := [(0, 5), (1, 5), (2, 6), (3, 6), (4, 6), (5, 6)]

private def rep6_27 : Labels 7 := [(1, 2), (1, 6), (2, 6), (3, 4), (3, 5), (4, 5)]

private def rep6_28 : Labels 7 := [(1, 5), (2, 5), (3, 4), (3, 6), (4, 6), (5, 6)]

private def rep6_29 : Labels 7 := [(1, 6), (2, 6), (3, 4), (3, 5), (4, 6), (5, 6)]

private def rep6_30 : Labels 7 := [(1, 6), (2, 5), (3, 5), (3, 6), (4, 5), (4, 6)]

private def rep6_31 : Labels 7 := [(1, 5), (2, 6), (3, 6), (4, 5), (4, 6), (5, 6)]

def terminal6_16In : List (Labels 7) := [rep6_16, rep6_17, rep6_18, rep6_19, rep6_20, rep6_21, rep6_22, rep6_23, rep6_24, rep6_25, rep6_26, rep6_27, rep6_28, rep6_29, rep6_30, rep6_31]

def terminal6_16Out : List (Labels 7) := [rep6_25]

theorem terminal6_16 : TerminalCovers 8 terminal6_16In terminal6_16Out := by
  have checked : terminal6_16In.filter (usableFast 8) = terminal6_16Out := by
    have usable6_16 : usableFast 8 rep6_16 = false :=
      unusable_of_disconnected rep6_16 (disconnected_of_edge_cut rep6_16 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel))
    have usable6_17 : usableFast 8 rep6_17 = false :=
      unusable_of_disconnected rep6_17 (disconnected_of_edge_cut rep6_17 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel))
    have usable6_18 : usableFast 8 rep6_18 = false :=
      unusable_of_disconnected rep6_18 (disconnected_of_edge_cut rep6_18 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel))
    have usable6_19 : usableFast 8 rep6_19 = false :=
      unusable_of_disconnected rep6_19 (disconnected_of_edge_cut rep6_19 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel))
    have usable6_20 : usableFast 8 rep6_20 = false :=
      unusable_of_disconnected rep6_20 (disconnected_of_edge_cut rep6_20 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel))
    have usable6_21 : usableFast 8 rep6_21 = false :=
      unusable_of_disconnected rep6_21 (disconnected_of_edge_cut rep6_21 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel))
    have usable6_22 : usableFast 8 rep6_22 = false :=
      unusable_of_disconnected rep6_22 (disconnected_of_edge_cut rep6_22 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel))
    have usable6_23 : usableFast 8 rep6_23 = false :=
      unusable_of_disconnected rep6_23 (disconnected_of_edge_cut rep6_23 [0, 1, 2, 6] 0 3 (by decide +kernel) (by decide +kernel) (by decide +kernel))
    have usable6_24 : usableFast 8 rep6_24 = false :=
      unusable_of_nonlocal rep6_24 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
    have usable6_25 : usableFast 8 rep6_25 = true :=
      usable_of_connected rep6_25 (connected_of_spanning rep6_25 0 [(0, 6), (6, 1), (6, 4), (4, 5), (5, 2), (5, 3)] (by decide +kernel)) (by decide +kernel) (localFast_of_witness rep6_25 [2, 3, 0, 1, 4, 6, 5] (by decide +kernel))
    have usable6_26 : usableFast 8 rep6_26 = false :=
      unusable_of_nonlocal rep6_26 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
    have usable6_27 : usableFast 8 rep6_27 = false :=
      unusable_of_disconnected rep6_27 (disconnected_of_edge_cut rep6_27 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel))
    have usable6_28 : usableFast 8 rep6_28 = false :=
      unusable_of_disconnected rep6_28 (disconnected_of_edge_cut rep6_28 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel))
    have usable6_29 : usableFast 8 rep6_29 = false :=
      unusable_of_disconnected rep6_29 (disconnected_of_edge_cut rep6_29 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel))
    have usable6_30 : usableFast 8 rep6_30 = false :=
      unusable_of_disconnected rep6_30 (disconnected_of_edge_cut rep6_30 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel))
    have usable6_31 : usableFast 8 rep6_31 = false :=
      unusable_of_disconnected rep6_31 (disconnected_of_edge_cut rep6_31 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel))
    simp [terminal6_16In, terminal6_16Out, usable6_16, usable6_17, usable6_18, usable6_19, usable6_20, usable6_21, usable6_22, usable6_23, usable6_24, usable6_25, usable6_26, usable6_27, usable6_28, usable6_29, usable6_30, usable6_31]
  rw [← checked]
  exact terminalCovers_filter terminal6_16In

end AndresRezan.ConnectedCensus.EightOrder7
