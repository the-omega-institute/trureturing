/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderSeven/EightOrder7Terminal6Part0
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderSeven/EightOrder7Terminal6Part0
   mirror-E: none(waiver:deficit-eight-mathematical-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.paper_deficit_eight; instance=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderSeven/EightOrder7Terminal6Part0.terminal6_0
   digest: Eligible graph isomorphism class coverage at order seven and edge count 6. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.TerminalChecks

namespace AndresRezan.ConnectedCensus.EightOrder7

private def rep6_0 : Labels 7 := [(0, 3), (1, 2), (2, 3), (4, 5), (4, 6), (5, 6)]

private def rep6_1 : Labels 7 := [(0, 3), (1, 2), (2, 5), (3, 4), (4, 6), (5, 6)]

private def rep6_2 : Labels 7 := [(0, 3), (1, 4), (2, 6), (3, 5), (4, 6), (5, 6)]

private def rep6_3 : Labels 7 := [(0, 2), (1, 2), (3, 5), (3, 6), (4, 5), (4, 6)]

private def rep6_4 : Labels 7 := [(0, 3), (1, 6), (2, 6), (3, 4), (4, 5), (5, 6)]

private def rep6_5 : Labels 7 := [(0, 3), (1, 3), (2, 6), (4, 5), (4, 6), (5, 6)]

private def rep6_6 : Labels 7 := [(0, 4), (1, 5), (2, 5), (3, 6), (4, 6), (5, 6)]

private def rep6_7 : Labels 7 := [(0, 5), (1, 4), (2, 3), (3, 6), (4, 6), (5, 6)]

private def rep6_8 : Labels 7 := [(0, 1), (2, 5), (2, 6), (3, 4), (3, 6), (4, 5)]

private def rep6_9 : Labels 7 := [(0, 1), (2, 6), (3, 4), (3, 5), (4, 6), (5, 6)]

private def rep6_10 : Labels 7 := [(0, 1), (2, 3), (3, 6), (4, 5), (4, 6), (5, 6)]

private def rep6_11 : Labels 7 := [(0, 1), (2, 6), (3, 5), (4, 5), (4, 6), (5, 6)]

private def rep6_12 : Labels 7 := [(0, 5), (1, 4), (2, 6), (3, 6), (4, 6), (5, 6)]

private def rep6_13 : Labels 7 := [(0, 1), (2, 6), (3, 6), (4, 5), (4, 6), (5, 6)]

private def rep6_14 : Labels 7 := [(1, 5), (1, 6), (2, 4), (2, 6), (3, 4), (3, 5)]

private def rep6_15 : Labels 7 := [(1, 6), (2, 3), (2, 5), (3, 4), (4, 6), (5, 6)]

def terminal6_0In : List (Labels 7) := [rep6_0, rep6_1, rep6_2, rep6_3, rep6_4, rep6_5, rep6_6, rep6_7, rep6_8, rep6_9, rep6_10, rep6_11, rep6_12, rep6_13, rep6_14, rep6_15]

def terminal6_0Out : List (Labels 7) := [rep6_1, rep6_12]

theorem terminal6_0 : TerminalCovers 8 terminal6_0In terminal6_0Out := by
  have checked : terminal6_0In.filter (usableFast 8) = terminal6_0Out := by
    have usable6_0 : usableFast 8 rep6_0 = false :=
      unusable_of_disconnected rep6_0 (disconnected_of_edge_cut rep6_0 [0, 1, 2, 3] 0 4 (by decide +kernel) (by decide +kernel) (by decide +kernel))
    have usable6_1 : usableFast 8 rep6_1 = true :=
      usable_of_connected rep6_1 (connected_of_spanning rep6_1 0 [(0, 3), (3, 4), (4, 6), (6, 5), (5, 2), (2, 1)] (by decide +kernel)) (by decide +kernel) (localFast_of_witness rep6_1 [1, 0, 3, 2, 5, 4, 6] (by decide +kernel))
    have usable6_2 : usableFast 8 rep6_2 = false :=
      unusable_of_nonlocal rep6_2 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
    have usable6_3 : usableFast 8 rep6_3 = false :=
      unusable_of_disconnected rep6_3 (disconnected_of_edge_cut rep6_3 [0, 1, 2] 0 3 (by decide +kernel) (by decide +kernel) (by decide +kernel))
    have usable6_4 : usableFast 8 rep6_4 = false :=
      unusable_of_nonlocal rep6_4 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
    have usable6_5 : usableFast 8 rep6_5 = false :=
      unusable_of_disconnected rep6_5 (disconnected_of_edge_cut rep6_5 [0, 1, 3] 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel))
    have usable6_6 : usableFast 8 rep6_6 = false :=
      unusable_of_nonlocal rep6_6 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
    have usable6_7 : usableFast 8 rep6_7 = false :=
      unusable_of_nonlocal rep6_7 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
    have usable6_8 : usableFast 8 rep6_8 = false :=
      unusable_of_disconnected rep6_8 (disconnected_of_edge_cut rep6_8 [0, 1] 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel))
    have usable6_9 : usableFast 8 rep6_9 = false :=
      unusable_of_disconnected rep6_9 (disconnected_of_edge_cut rep6_9 [0, 1] 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel))
    have usable6_10 : usableFast 8 rep6_10 = false :=
      unusable_of_disconnected rep6_10 (disconnected_of_edge_cut rep6_10 [0, 1] 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel))
    have usable6_11 : usableFast 8 rep6_11 = false :=
      unusable_of_disconnected rep6_11 (disconnected_of_edge_cut rep6_11 [0, 1] 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel))
    have usable6_12 : usableFast 8 rep6_12 = true :=
      usable_of_connected rep6_12 (connected_of_spanning rep6_12 0 [(0, 5), (5, 6), (6, 2), (6, 3), (6, 4), (4, 1)] (by decide +kernel)) (by decide +kernel) (localFast_of_witness rep6_12 [1, 0, 3, 2, 5, 4, 6] (by decide +kernel))
    have usable6_13 : usableFast 8 rep6_13 = false :=
      unusable_of_disconnected rep6_13 (disconnected_of_edge_cut rep6_13 [0, 1] 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel))
    have usable6_14 : usableFast 8 rep6_14 = false :=
      unusable_of_disconnected rep6_14 (disconnected_of_edge_cut rep6_14 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel))
    have usable6_15 : usableFast 8 rep6_15 = false :=
      unusable_of_disconnected rep6_15 (disconnected_of_edge_cut rep6_15 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel))
    simp [terminal6_0In, terminal6_0Out, usable6_0, usable6_1, usable6_2, usable6_3, usable6_4, usable6_5, usable6_6, usable6_7, usable6_8, usable6_9, usable6_10, usable6_11, usable6_12, usable6_13, usable6_14, usable6_15]
  rw [← checked]
  exact terminalCovers_filter terminal6_0In

end AndresRezan.ConnectedCensus.EightOrder7
