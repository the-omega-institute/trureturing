/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderSeven/EightOrder7Terminal8Part5
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderSeven/EightOrder7Terminal8Part5
   mirror-E: none(waiver:deficit-eight-mathematical-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.paper_deficit_eight; instance=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderSeven/EightOrder7Terminal8Part5.terminal8_80
   digest: Eligible graph isomorphism class coverage at order seven and edge count 8. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.TerminalChecks

namespace AndresRezan.ConnectedCensus.EightOrder7

private def rep8_80 : Labels 7 := [(1, 6), (2, 5), (2, 6), (3, 4), (3, 6), (4, 5), (4, 6), (5, 6)]

private def rep8_81 : Labels 7 := [(1, 6), (2, 3), (2, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)]

private def rep8_82 : Labels 7 := [(1, 2), (1, 6), (2, 6), (3, 4), (3, 5), (4, 5), (4, 6), (5, 6)]

private def rep8_83 : Labels 7 := [(1, 2), (1, 6), (2, 6), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)]

private def rep8_84 : Labels 7 := [(1, 2), (2, 6), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)]

private def rep8_85 : Labels 7 := [(1, 4), (2, 5), (2, 6), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)]

private def rep8_86 : Labels 7 := [(1, 6), (2, 5), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)]

private def rep8_87 : Labels 7 := [(0, 6), (1, 6), (2, 6), (3, 4), (3, 5), (4, 5), (4, 6), (5, 6)]

private def rep8_88 : Labels 7 := [(0, 6), (1, 6), (2, 5), (2, 6), (3, 5), (3, 6), (4, 5), (4, 6)]

private def rep8_89 : Labels 7 := [(0, 6), (1, 6), (2, 6), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)]

private def rep8_90 : Labels 7 := [(0, 6), (1, 5), (2, 5), (2, 6), (3, 5), (3, 6), (4, 5), (4, 6)]

private def rep8_91 : Labels 7 := [(0, 5), (1, 6), (2, 6), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)]

private def rep8_92 : Labels 7 := [(1, 6), (2, 6), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)]

private def rep8_93 : Labels 7 := [(1, 5), (1, 6), (2, 5), (2, 6), (3, 5), (3, 6), (4, 5), (4, 6)]

private def rep8_94 : Labels 7 := [(1, 6), (2, 5), (2, 6), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)]

private def rep8_95 : Labels 7 := [(2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6), (4, 6), (5, 6)]

def terminal8_80In : List (Labels 7) := [rep8_80, rep8_81, rep8_82, rep8_83, rep8_84, rep8_85, rep8_86, rep8_87, rep8_88, rep8_89, rep8_90, rep8_91, rep8_92, rep8_93, rep8_94, rep8_95]

def terminal8_80Out : List (Labels 7) := [rep8_90]

theorem terminal8_80 : TerminalCovers 8 terminal8_80In terminal8_80Out := by
  have checked : terminal8_80In.filter (usableFast 8) = terminal8_80Out := by
    have usable8_80 : usableFast 8 rep8_80 = false :=
      unusable_of_disconnected rep8_80 (disconnected_of_edge_cut rep8_80 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel))
    have usable8_81 : usableFast 8 rep8_81 = false :=
      unusable_of_disconnected rep8_81 (disconnected_of_edge_cut rep8_81 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel))
    have usable8_82 : usableFast 8 rep8_82 = false :=
      unusable_of_disconnected rep8_82 (disconnected_of_edge_cut rep8_82 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel))
    have usable8_83 : usableFast 8 rep8_83 = false :=
      unusable_of_disconnected rep8_83 (disconnected_of_edge_cut rep8_83 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel))
    have usable8_84 : usableFast 8 rep8_84 = false :=
      unusable_of_disconnected rep8_84 (disconnected_of_edge_cut rep8_84 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel))
    have usable8_85 : usableFast 8 rep8_85 = false :=
      unusable_of_disconnected rep8_85 (disconnected_of_edge_cut rep8_85 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel))
    have usable8_86 : usableFast 8 rep8_86 = false :=
      unusable_of_disconnected rep8_86 (disconnected_of_edge_cut rep8_86 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel))
    have usable8_87 : usableFast 8 rep8_87 = false :=
      unusable_of_nonlocal rep8_87 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
    have usable8_88 : usableFast 8 rep8_88 = false :=
      unusable_of_nonlocal rep8_88 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
    have usable8_89 : usableFast 8 rep8_89 = false :=
      unusable_of_nonlocal rep8_89 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
    have usable8_90 : usableFast 8 rep8_90 = true :=
      usable_of_connected rep8_90 (connected_of_spanning rep8_90 0 [(0, 6), (6, 2), (6, 3), (6, 4), (2, 5), (5, 1)] (by decide +kernel)) (by decide +kernel) (localFast_of_witness rep8_90 [1, 0, 2, 3, 4, 6, 5] (by decide +kernel))
    have usable8_91 : usableFast 8 rep8_91 = false :=
      unusable_of_nonlocal rep8_91 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
    have usable8_92 : usableFast 8 rep8_92 = false :=
      unusable_of_disconnected rep8_92 (disconnected_of_edge_cut rep8_92 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel))
    have usable8_93 : usableFast 8 rep8_93 = false :=
      unusable_of_disconnected rep8_93 (disconnected_of_edge_cut rep8_93 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel))
    have usable8_94 : usableFast 8 rep8_94 = false :=
      unusable_of_disconnected rep8_94 (disconnected_of_edge_cut rep8_94 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel))
    have usable8_95 : usableFast 8 rep8_95 = false :=
      unusable_of_disconnected rep8_95 (disconnected_of_edge_cut rep8_95 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel))
    simp [terminal8_80In, terminal8_80Out, usable8_80, usable8_81, usable8_82, usable8_83, usable8_84, usable8_85, usable8_86, usable8_87, usable8_88, usable8_89, usable8_90, usable8_91, usable8_92, usable8_93, usable8_94, usable8_95]
  rw [← checked]
  exact terminalCovers_filter terminal8_80In

end AndresRezan.ConnectedCensus.EightOrder7
