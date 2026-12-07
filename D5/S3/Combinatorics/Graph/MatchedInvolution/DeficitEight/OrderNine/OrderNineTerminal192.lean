/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderNine/OrderNineTerminal192
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderNine/OrderNineTerminal192
   mirror-E: none(waiver:deficit-eight-mathematical-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.paper_deficit_eight; instance=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderNine/OrderNineTerminal192.terminal9_192_usable
   digest: The batch represents exactly the eligible graph isomorphism classes of its input. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.TerminalChecks

namespace AndresRezan.ConnectedCensus.EightOrder9

def rep192 : Labels 9 := [(1, 6), (2, 6), (3, 7), (4, 5), (4, 8), (5, 8), (6, 7), (7, 8)]

def rep193 : Labels 9 := [(1, 4), (2, 7), (3, 7), (4, 8), (5, 6), (5, 8), (6, 8), (7, 8)]

def rep194 : Labels 9 := [(1, 7), (2, 6), (3, 8), (4, 8), (5, 6), (5, 7), (6, 8), (7, 8)]

def rep195 : Labels 9 := [(1, 6), (2, 6), (3, 7), (4, 8), (5, 7), (5, 8), (6, 8), (7, 8)]

def rep196 : Labels 9 := [(1, 5), (2, 6), (3, 8), (4, 8), (5, 7), (6, 7), (6, 8), (7, 8)]

def rep197 : Labels 9 := [(1, 5), (2, 5), (3, 7), (4, 6), (5, 8), (6, 7), (6, 8), (7, 8)]

def rep198 : Labels 9 := [(1, 8), (2, 8), (3, 4), (3, 5), (4, 5), (6, 7), (6, 8), (7, 8)]

def rep199 : Labels 9 := [(1, 4), (2, 8), (3, 8), (4, 8), (5, 6), (5, 7), (6, 7), (7, 8)]

def rep200 : Labels 9 := [(1, 4), (2, 8), (3, 8), (4, 8), (5, 6), (5, 7), (6, 8), (7, 8)]

def rep201 : Labels 9 := [(1, 7), (2, 8), (3, 8), (4, 5), (4, 7), (5, 8), (6, 7), (6, 8)]

def rep202 : Labels 9 := [(1, 4), (2, 8), (3, 8), (4, 5), (5, 8), (6, 7), (6, 8), (7, 8)]

def rep203 : Labels 9 := [(1, 4), (2, 7), (3, 8), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8)]

def rep204 : Labels 9 := [(1, 6), (2, 7), (3, 8), (4, 8), (5, 6), (5, 8), (6, 7), (7, 8)]

def rep205 : Labels 9 := [(1, 5), (2, 7), (3, 8), (4, 8), (5, 8), (6, 7), (6, 8), (7, 8)]

def rep206 : Labels 9 := [(1, 6), (2, 6), (3, 8), (4, 8), (5, 7), (5, 8), (6, 7), (7, 8)]

def rep207 : Labels 9 := [(1, 8), (2, 8), (3, 7), (4, 7), (5, 6), (5, 8), (6, 7), (7, 8)]

def terminal9_192Input : List (Labels 9) := [rep192, rep193, rep194, rep195, rep196, rep197, rep198, rep199, rep200, rep201, rep202, rep203, rep204, rep205, rep206, rep207]
def terminal9_192Selected : List (Labels 9) := []
theorem terminal9_192_usable : TerminalCovers 8 terminal9_192Input terminal9_192Selected := by
  have checked : terminal9_192Input.filter (usableFast 8) = terminal9_192Selected := by
    have disconnected192 : ¬ (graphOf rep192).Connected :=
      disconnected_of_edge_cut rep192 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable192 : usableFast 8 rep192 = false :=
      unusable_of_disconnected rep192 disconnected192
    have disconnected193 : ¬ (graphOf rep193).Connected :=
      disconnected_of_edge_cut rep193 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable193 : usableFast 8 rep193 = false :=
      unusable_of_disconnected rep193 disconnected193
    have disconnected194 : ¬ (graphOf rep194).Connected :=
      disconnected_of_edge_cut rep194 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable194 : usableFast 8 rep194 = false :=
      unusable_of_disconnected rep194 disconnected194
    have disconnected195 : ¬ (graphOf rep195).Connected :=
      disconnected_of_edge_cut rep195 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable195 : usableFast 8 rep195 = false :=
      unusable_of_disconnected rep195 disconnected195
    have disconnected196 : ¬ (graphOf rep196).Connected :=
      disconnected_of_edge_cut rep196 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable196 : usableFast 8 rep196 = false :=
      unusable_of_disconnected rep196 disconnected196
    have disconnected197 : ¬ (graphOf rep197).Connected :=
      disconnected_of_edge_cut rep197 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable197 : usableFast 8 rep197 = false :=
      unusable_of_disconnected rep197 disconnected197
    have disconnected198 : ¬ (graphOf rep198).Connected :=
      disconnected_of_edge_cut rep198 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable198 : usableFast 8 rep198 = false :=
      unusable_of_disconnected rep198 disconnected198
    have disconnected199 : ¬ (graphOf rep199).Connected :=
      disconnected_of_edge_cut rep199 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable199 : usableFast 8 rep199 = false :=
      unusable_of_disconnected rep199 disconnected199
    have disconnected200 : ¬ (graphOf rep200).Connected :=
      disconnected_of_edge_cut rep200 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable200 : usableFast 8 rep200 = false :=
      unusable_of_disconnected rep200 disconnected200
    have disconnected201 : ¬ (graphOf rep201).Connected :=
      disconnected_of_edge_cut rep201 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable201 : usableFast 8 rep201 = false :=
      unusable_of_disconnected rep201 disconnected201
    have disconnected202 : ¬ (graphOf rep202).Connected :=
      disconnected_of_edge_cut rep202 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable202 : usableFast 8 rep202 = false :=
      unusable_of_disconnected rep202 disconnected202
    have disconnected203 : ¬ (graphOf rep203).Connected :=
      disconnected_of_edge_cut rep203 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable203 : usableFast 8 rep203 = false :=
      unusable_of_disconnected rep203 disconnected203
    have disconnected204 : ¬ (graphOf rep204).Connected :=
      disconnected_of_edge_cut rep204 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable204 : usableFast 8 rep204 = false :=
      unusable_of_disconnected rep204 disconnected204
    have disconnected205 : ¬ (graphOf rep205).Connected :=
      disconnected_of_edge_cut rep205 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable205 : usableFast 8 rep205 = false :=
      unusable_of_disconnected rep205 disconnected205
    have disconnected206 : ¬ (graphOf rep206).Connected :=
      disconnected_of_edge_cut rep206 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable206 : usableFast 8 rep206 = false :=
      unusable_of_disconnected rep206 disconnected206
    have disconnected207 : ¬ (graphOf rep207).Connected :=
      disconnected_of_edge_cut rep207 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable207 : usableFast 8 rep207 = false :=
      unusable_of_disconnected rep207 disconnected207
    simp [terminal9_192Input, terminal9_192Selected, usable192, usable193, usable194, usable195, usable196, usable197, usable198, usable199, usable200, usable201, usable202, usable203, usable204, usable205, usable206, usable207]
  rw [← checked]
  exact terminalCovers_filter terminal9_192Input

end AndresRezan.ConnectedCensus.EightOrder9
