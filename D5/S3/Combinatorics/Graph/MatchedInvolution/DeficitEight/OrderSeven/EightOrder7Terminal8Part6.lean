/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderSeven/EightOrder7Terminal8Part6
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderSeven/EightOrder7Terminal8Part6
   mirror-E: none(waiver:deficit-eight-mathematical-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.paper_deficit_eight; instance=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderSeven/EightOrder7Terminal8Part6.terminal8_96
   digest: Eligible graph isomorphism class coverage at order seven and edge count 8. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.TerminalChecks

namespace AndresRezan.ConnectedCensus.EightOrder7

private def rep8_96 : Labels 7 := [(2, 5), (2, 6), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)]

def terminal8_96In : List (Labels 7) := [rep8_96]

def terminal8_96Out : List (Labels 7) := []

theorem terminal8_96 : TerminalCovers 8 terminal8_96In terminal8_96Out := by
  have checked : terminal8_96In.filter (usableFast 8) = terminal8_96Out := by
    have usable8_96 : usableFast 8 rep8_96 = false :=
      unusable_of_disconnected rep8_96 (disconnected_of_edge_cut rep8_96 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel))
    simp [terminal8_96In, terminal8_96Out, usable8_96]
  rw [← checked]
  exact terminalCovers_filter terminal8_96In

end AndresRezan.ConnectedCensus.EightOrder7
