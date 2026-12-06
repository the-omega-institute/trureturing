/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderSeven/EightOrder7Terminal8Part4
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderSeven/EightOrder7Terminal8Part4
   mirror-E: none(waiver:deficit-eight-mathematical-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.paper_deficit_eight; instance=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderSeven/EightOrder7Terminal8Part4.terminal8_64
   digest: Eligible graph isomorphism class coverage at order seven and edge count 8. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.TerminalChecks

namespace AndresRezan.ConnectedCensus.EightOrder7

private def rep8_64 : Labels 7 := [(0, 1), (2, 5), (2, 6), (3, 4), (3, 6), (4, 5), (4, 6), (5, 6)]

private def rep8_65 : Labels 7 := [(0, 1), (2, 5), (2, 6), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)]

private def rep8_66 : Labels 7 := [(0, 1), (2, 6), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)]

private def rep8_67 : Labels 7 := [(0, 6), (1, 6), (2, 5), (2, 6), (3, 4), (3, 6), (4, 6), (5, 6)]

private def rep8_68 : Labels 7 := [(1, 3), (1, 5), (2, 3), (2, 4), (3, 6), (4, 5), (4, 6), (5, 6)]

private def rep8_69 : Labels 7 := [(1, 4), (1, 5), (2, 5), (2, 6), (3, 4), (3, 6), (4, 6), (5, 6)]

private def rep8_70 : Labels 7 := [(1, 4), (1, 6), (2, 3), (2, 5), (3, 5), (3, 6), (4, 5), (4, 6)]

private def rep8_71 : Labels 7 := [(1, 2), (1, 4), (2, 3), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)]

private def rep8_72 : Labels 7 := [(1, 2), (1, 4), (2, 6), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)]

private def rep8_73 : Labels 7 := [(1, 5), (1, 6), (2, 3), (2, 4), (3, 5), (3, 6), (4, 5), (4, 6)]

private def rep8_74 : Labels 7 := [(1, 4), (1, 6), (2, 4), (2, 6), (3, 5), (3, 6), (4, 5), (5, 6)]

private def rep8_75 : Labels 7 := [(1, 2), (1, 6), (2, 5), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)]

private def rep8_76 : Labels 7 := [(1, 2), (2, 3), (2, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)]

private def rep8_77 : Labels 7 := [(1, 3), (2, 4), (2, 6), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)]

private def rep8_78 : Labels 7 := [(1, 6), (2, 3), (2, 6), (3, 4), (3, 5), (4, 5), (4, 6), (5, 6)]

private def rep8_79 : Labels 7 := [(1, 5), (2, 4), (2, 6), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)]

def terminal8_64In : List (Labels 7) := [rep8_64, rep8_65, rep8_66, rep8_67, rep8_68, rep8_69, rep8_70, rep8_71, rep8_72, rep8_73, rep8_74, rep8_75, rep8_76, rep8_77, rep8_78, rep8_79]

def terminal8_64Out : List (Labels 7) := [rep8_67]

theorem terminal8_64 : TerminalCovers 8 terminal8_64In terminal8_64Out := by
  have checked : terminal8_64In.filter (usableFast 8) = terminal8_64Out := by
    have usable8_64 : usableFast 8 rep8_64 = false :=
      unusable_of_disconnected rep8_64 (disconnected_of_edge_cut rep8_64 [0, 1] 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel))
    have usable8_65 : usableFast 8 rep8_65 = false :=
      unusable_of_disconnected rep8_65 (disconnected_of_edge_cut rep8_65 [0, 1] 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel))
    have usable8_66 : usableFast 8 rep8_66 = false :=
      unusable_of_disconnected rep8_66 (disconnected_of_edge_cut rep8_66 [0, 1] 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel))
    have usable8_67 : usableFast 8 rep8_67 = true :=
      usable_of_connected rep8_67 (connected_of_spanning rep8_67 0 [(0, 6), (6, 1), (6, 2), (6, 3), (6, 4), (6, 5)] (by decide +kernel)) (by decide +kernel) (localFast_of_witness rep8_67 [1, 0, 3, 2, 5, 4, 6] (by decide +kernel))
    have usable8_68 : usableFast 8 rep8_68 = false :=
      unusable_of_disconnected rep8_68 (disconnected_of_edge_cut rep8_68 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel))
    have usable8_69 : usableFast 8 rep8_69 = false :=
      unusable_of_disconnected rep8_69 (disconnected_of_edge_cut rep8_69 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel))
    have usable8_70 : usableFast 8 rep8_70 = false :=
      unusable_of_disconnected rep8_70 (disconnected_of_edge_cut rep8_70 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel))
    have usable8_71 : usableFast 8 rep8_71 = false :=
      unusable_of_disconnected rep8_71 (disconnected_of_edge_cut rep8_71 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel))
    have usable8_72 : usableFast 8 rep8_72 = false :=
      unusable_of_disconnected rep8_72 (disconnected_of_edge_cut rep8_72 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel))
    have usable8_73 : usableFast 8 rep8_73 = false :=
      unusable_of_disconnected rep8_73 (disconnected_of_edge_cut rep8_73 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel))
    have usable8_74 : usableFast 8 rep8_74 = false :=
      unusable_of_disconnected rep8_74 (disconnected_of_edge_cut rep8_74 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel))
    have usable8_75 : usableFast 8 rep8_75 = false :=
      unusable_of_disconnected rep8_75 (disconnected_of_edge_cut rep8_75 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel))
    have usable8_76 : usableFast 8 rep8_76 = false :=
      unusable_of_disconnected rep8_76 (disconnected_of_edge_cut rep8_76 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel))
    have usable8_77 : usableFast 8 rep8_77 = false :=
      unusable_of_disconnected rep8_77 (disconnected_of_edge_cut rep8_77 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel))
    have usable8_78 : usableFast 8 rep8_78 = false :=
      unusable_of_disconnected rep8_78 (disconnected_of_edge_cut rep8_78 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel))
    have usable8_79 : usableFast 8 rep8_79 = false :=
      unusable_of_disconnected rep8_79 (disconnected_of_edge_cut rep8_79 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel))
    simp [terminal8_64In, terminal8_64Out, usable8_64, usable8_65, usable8_66, usable8_67, usable8_68, usable8_69, usable8_70, usable8_71, usable8_72, usable8_73, usable8_74, usable8_75, usable8_76, usable8_77, usable8_78, usable8_79]
  rw [← checked]
  exact terminalCovers_filter terminal8_64In

end AndresRezan.ConnectedCensus.EightOrder7
