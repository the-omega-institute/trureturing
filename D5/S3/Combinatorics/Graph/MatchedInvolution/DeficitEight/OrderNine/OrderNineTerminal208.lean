/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderNine/OrderNineTerminal208
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderNine/OrderNineTerminal208
   mirror-E: none(waiver:deficit-eight-mathematical-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.paper_deficit_eight; instance=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderNine/OrderNineTerminal208.terminal9_208_usable
   digest: The batch represents exactly the eligible graph isomorphism classes of its input. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.TerminalChecks

namespace AndresRezan.ConnectedCensus.EightOrder9

def rep208 : Labels 9 := [(1, 7), (2, 7), (3, 8), (4, 5), (4, 8), (5, 8), (6, 7), (6, 8)]

def rep209 : Labels 9 := [(1, 7), (2, 7), (3, 8), (4, 8), (5, 6), (5, 8), (6, 8), (7, 8)]

def rep210 : Labels 9 := [(1, 4), (2, 8), (3, 8), (4, 7), (5, 7), (5, 8), (6, 7), (6, 8)]

def rep211 : Labels 9 := [(1, 5), (2, 7), (3, 7), (4, 8), (5, 8), (6, 7), (6, 8), (7, 8)]

def rep212 : Labels 9 := [(1, 6), (2, 8), (3, 8), (4, 7), (5, 7), (6, 7), (6, 8), (7, 8)]

def rep213 : Labels 9 := [(1, 2), (3, 8), (4, 8), (5, 6), (5, 7), (6, 7), (6, 8), (7, 8)]

def rep214 : Labels 9 := [(1, 2), (3, 8), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8)]

def rep215 : Labels 9 := [(1, 2), (3, 8), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]

def rep216 : Labels 9 := [(1, 2), (3, 8), (4, 7), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]

def rep217 : Labels 9 := [(0, 8), (1, 8), (2, 8), (3, 8), (4, 6), (4, 7), (5, 6), (5, 7)]

def rep218 : Labels 9 := [(0, 7), (1, 8), (2, 8), (3, 8), (4, 8), (5, 6), (5, 7), (6, 7)]

def rep219 : Labels 9 := [(0, 5), (1, 8), (2, 8), (3, 8), (4, 8), (5, 6), (6, 7), (7, 8)]

def rep220 : Labels 9 := [(0, 6), (1, 7), (2, 8), (3, 8), (4, 8), (5, 8), (6, 7), (7, 8)]

def rep221 : Labels 9 := [(0, 7), (1, 6), (2, 8), (3, 8), (4, 8), (5, 8), (6, 8), (7, 8)]

def rep222 : Labels 9 := [(0, 1), (2, 8), (3, 8), (4, 8), (5, 8), (6, 7), (6, 8), (7, 8)]

def rep223 : Labels 9 := [(1, 6), (2, 6), (3, 6), (4, 7), (4, 8), (5, 7), (5, 8), (7, 8)]

def terminal9_208Input : List (Labels 9) := [rep208, rep209, rep210, rep211, rep212, rep213, rep214, rep215, rep216, rep217, rep218, rep219, rep220, rep221, rep222, rep223]
def terminal9_208Selected : List (Labels 9) := [rep221]
theorem terminal9_208_usable : TerminalCovers 8 terminal9_208Input terminal9_208Selected := by
  have checked : terminal9_208Input.filter (usableFast 8) = terminal9_208Selected := by
    have disconnected208 : ¬ (graphOf rep208).Connected :=
      disconnected_of_edge_cut rep208 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable208 : usableFast 8 rep208 = false :=
      unusable_of_disconnected rep208 disconnected208
    have disconnected209 : ¬ (graphOf rep209).Connected :=
      disconnected_of_edge_cut rep209 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable209 : usableFast 8 rep209 = false :=
      unusable_of_disconnected rep209 disconnected209
    have disconnected210 : ¬ (graphOf rep210).Connected :=
      disconnected_of_edge_cut rep210 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable210 : usableFast 8 rep210 = false :=
      unusable_of_disconnected rep210 disconnected210
    have disconnected211 : ¬ (graphOf rep211).Connected :=
      disconnected_of_edge_cut rep211 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable211 : usableFast 8 rep211 = false :=
      unusable_of_disconnected rep211 disconnected211
    have disconnected212 : ¬ (graphOf rep212).Connected :=
      disconnected_of_edge_cut rep212 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable212 : usableFast 8 rep212 = false :=
      unusable_of_disconnected rep212 disconnected212
    have disconnected213 : ¬ (graphOf rep213).Connected :=
      disconnected_of_edge_cut rep213 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable213 : usableFast 8 rep213 = false :=
      unusable_of_disconnected rep213 disconnected213
    have disconnected214 : ¬ (graphOf rep214).Connected :=
      disconnected_of_edge_cut rep214 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable214 : usableFast 8 rep214 = false :=
      unusable_of_disconnected rep214 disconnected214
    have disconnected215 : ¬ (graphOf rep215).Connected :=
      disconnected_of_edge_cut rep215 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable215 : usableFast 8 rep215 = false :=
      unusable_of_disconnected rep215 disconnected215
    have disconnected216 : ¬ (graphOf rep216).Connected :=
      disconnected_of_edge_cut rep216 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable216 : usableFast 8 rep216 = false :=
      unusable_of_disconnected rep216 disconnected216
    have disconnected217 : ¬ (graphOf rep217).Connected :=
      disconnected_of_edge_cut rep217 [0, 1, 2, 3, 8] 0 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable217 : usableFast 8 rep217 = false :=
      unusable_of_disconnected rep217 disconnected217
    have disconnected218 : ¬ (graphOf rep218).Connected :=
      disconnected_of_edge_cut rep218 [0, 5, 6, 7] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable218 : usableFast 8 rep218 = false :=
      unusable_of_disconnected rep218 disconnected218
    have usable219 : usableFast 8 rep219 = false :=
      unusable_of_nonlocal rep219 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
    have usable220 : usableFast 8 rep220 = false :=
      unusable_of_nonlocal rep220 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
    have isConnected221 : (graphOf rep221).Connected :=
      connected_of_spanning rep221 0 [(0, 7), (7, 8), (8, 2), (8, 3), (8, 4), (8, 5), (8, 6), (6, 1)] (by decide +kernel)
    have usable221 : usableFast 8 rep221 = true :=
      usable_of_connected rep221 isConnected221 (by decide +kernel)
        (localFast_of_witness rep221 [1, 0, 3, 2, 5, 4, 7, 6, 8] (by decide +kernel))
    have disconnected222 : ¬ (graphOf rep222).Connected :=
      disconnected_of_edge_cut rep222 [0, 1] 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable222 : usableFast 8 rep222 = false :=
      unusable_of_disconnected rep222 disconnected222
    have disconnected223 : ¬ (graphOf rep223).Connected :=
      disconnected_of_edge_cut rep223 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable223 : usableFast 8 rep223 = false :=
      unusable_of_disconnected rep223 disconnected223
    simp [terminal9_208Input, terminal9_208Selected, usable208, usable209, usable210, usable211, usable212, usable213, usable214, usable215, usable216, usable217, usable218, usable219, usable220, usable221, usable222, usable223]
  rw [← checked]
  exact terminalCovers_filter terminal9_208Input

end AndresRezan.ConnectedCensus.EightOrder9
