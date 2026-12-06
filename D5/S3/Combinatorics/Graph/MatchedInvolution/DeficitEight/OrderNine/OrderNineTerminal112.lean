/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderNine/OrderNineTerminal112
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderNine/OrderNineTerminal112
   mirror-E: none(waiver:deficit-eight-mathematical-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.paper_deficit_eight; instance=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderNine/OrderNineTerminal112.terminal9_112_usable
   digest: The batch represents exactly the eligible graph isomorphism classes of its input. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.TerminalChecks

namespace AndresRezan.ConnectedCensus.EightOrder9

def rep112 : Labels 9 := [(1, 2), (3, 6), (3, 8), (4, 5), (4, 8), (5, 7), (6, 7), (7, 8)]

def rep113 : Labels 9 := [(1, 2), (3, 4), (3, 8), (4, 7), (5, 7), (5, 8), (6, 7), (6, 8)]

def rep114 : Labels 9 := [(1, 2), (3, 6), (4, 6), (4, 7), (5, 7), (5, 8), (6, 8), (7, 8)]

def rep115 : Labels 9 := [(1, 2), (3, 8), (4, 5), (4, 7), (5, 8), (6, 7), (6, 8), (7, 8)]

def rep116 : Labels 9 := [(1, 2), (3, 6), (4, 5), (4, 8), (5, 7), (6, 7), (6, 8), (7, 8)]

def rep117 : Labels 9 := [(1, 2), (3, 4), (3, 8), (4, 8), (5, 6), (5, 7), (6, 7), (7, 8)]

def rep118 : Labels 9 := [(1, 2), (3, 4), (3, 5), (4, 8), (5, 8), (6, 7), (6, 8), (7, 8)]

def rep119 : Labels 9 := [(1, 2), (3, 7), (4, 5), (4, 8), (5, 8), (6, 7), (6, 8), (7, 8)]

def rep120 : Labels 9 := [(1, 2), (3, 4), (4, 6), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]

def rep121 : Labels 9 := [(1, 2), (3, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8)]

def rep122 : Labels 9 := [(1, 2), (3, 4), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]

def rep123 : Labels 9 := [(1, 2), (3, 6), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]

def rep124 : Labels 9 := [(1, 2), (3, 6), (4, 5), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]

def rep125 : Labels 9 := [(1, 5), (2, 4), (3, 8), (4, 8), (5, 8), (6, 7), (6, 8), (7, 8)]

def rep126 : Labels 9 := [(1, 2), (3, 8), (4, 7), (4, 8), (5, 6), (5, 8), (6, 8), (7, 8)]

def rep127 : Labels 9 := [(1, 4), (2, 3), (5, 6), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]

def terminal9_112Input : List (Labels 9) := [rep112, rep113, rep114, rep115, rep116, rep117, rep118, rep119, rep120, rep121, rep122, rep123, rep124, rep125, rep126, rep127]
def terminal9_112Selected : List (Labels 9) := []
theorem terminal9_112_usable : TerminalCovers 8 terminal9_112Input terminal9_112Selected := by
  have checked : terminal9_112Input.filter (usableFast 8) = terminal9_112Selected := by
    have disconnected112 : ¬ (graphOf rep112).Connected :=
      disconnected_of_edge_cut rep112 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable112 : usableFast 8 rep112 = false :=
      unusable_of_disconnected rep112 disconnected112
    have disconnected113 : ¬ (graphOf rep113).Connected :=
      disconnected_of_edge_cut rep113 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable113 : usableFast 8 rep113 = false :=
      unusable_of_disconnected rep113 disconnected113
    have disconnected114 : ¬ (graphOf rep114).Connected :=
      disconnected_of_edge_cut rep114 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable114 : usableFast 8 rep114 = false :=
      unusable_of_disconnected rep114 disconnected114
    have disconnected115 : ¬ (graphOf rep115).Connected :=
      disconnected_of_edge_cut rep115 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable115 : usableFast 8 rep115 = false :=
      unusable_of_disconnected rep115 disconnected115
    have disconnected116 : ¬ (graphOf rep116).Connected :=
      disconnected_of_edge_cut rep116 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable116 : usableFast 8 rep116 = false :=
      unusable_of_disconnected rep116 disconnected116
    have disconnected117 : ¬ (graphOf rep117).Connected :=
      disconnected_of_edge_cut rep117 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable117 : usableFast 8 rep117 = false :=
      unusable_of_disconnected rep117 disconnected117
    have disconnected118 : ¬ (graphOf rep118).Connected :=
      disconnected_of_edge_cut rep118 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable118 : usableFast 8 rep118 = false :=
      unusable_of_disconnected rep118 disconnected118
    have disconnected119 : ¬ (graphOf rep119).Connected :=
      disconnected_of_edge_cut rep119 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable119 : usableFast 8 rep119 = false :=
      unusable_of_disconnected rep119 disconnected119
    have disconnected120 : ¬ (graphOf rep120).Connected :=
      disconnected_of_edge_cut rep120 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable120 : usableFast 8 rep120 = false :=
      unusable_of_disconnected rep120 disconnected120
    have disconnected121 : ¬ (graphOf rep121).Connected :=
      disconnected_of_edge_cut rep121 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable121 : usableFast 8 rep121 = false :=
      unusable_of_disconnected rep121 disconnected121
    have disconnected122 : ¬ (graphOf rep122).Connected :=
      disconnected_of_edge_cut rep122 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable122 : usableFast 8 rep122 = false :=
      unusable_of_disconnected rep122 disconnected122
    have disconnected123 : ¬ (graphOf rep123).Connected :=
      disconnected_of_edge_cut rep123 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable123 : usableFast 8 rep123 = false :=
      unusable_of_disconnected rep123 disconnected123
    have disconnected124 : ¬ (graphOf rep124).Connected :=
      disconnected_of_edge_cut rep124 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable124 : usableFast 8 rep124 = false :=
      unusable_of_disconnected rep124 disconnected124
    have disconnected125 : ¬ (graphOf rep125).Connected :=
      disconnected_of_edge_cut rep125 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable125 : usableFast 8 rep125 = false :=
      unusable_of_disconnected rep125 disconnected125
    have disconnected126 : ¬ (graphOf rep126).Connected :=
      disconnected_of_edge_cut rep126 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable126 : usableFast 8 rep126 = false :=
      unusable_of_disconnected rep126 disconnected126
    have disconnected127 : ¬ (graphOf rep127).Connected :=
      disconnected_of_edge_cut rep127 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable127 : usableFast 8 rep127 = false :=
      unusable_of_disconnected rep127 disconnected127
    simp [terminal9_112Input, terminal9_112Selected, usable112, usable113, usable114, usable115, usable116, usable117, usable118, usable119, usable120, usable121, usable122, usable123, usable124, usable125, usable126, usable127]
  rw [← checked]
  exact terminalCovers_filter terminal9_112Input

end AndresRezan.ConnectedCensus.EightOrder9
