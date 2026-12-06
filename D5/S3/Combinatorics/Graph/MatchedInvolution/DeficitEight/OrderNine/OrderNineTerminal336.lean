/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderNine/OrderNineTerminal336
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderNine/OrderNineTerminal336
   mirror-E: none(waiver:deficit-eight-mathematical-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.paper_deficit_eight; instance=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderNine/OrderNineTerminal336.terminal9_336_usable
   digest: The batch represents exactly the eligible graph isomorphism classes of its input. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.TerminalChecks

namespace AndresRezan.ConnectedCensus.EightOrder9

def rep336 : Labels 9 := [(2, 7), (3, 8), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]

def rep337 : Labels 9 := [(3, 8), (4, 8), (5, 6), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]

def rep338 : Labels 9 := [(3, 7), (3, 8), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8)]

def rep339 : Labels 9 := [(3, 8), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]

def rep340 : Labels 9 := [(0, 7), (1, 8), (2, 8), (3, 8), (4, 8), (5, 8), (6, 8), (7, 8)]

def rep341 : Labels 9 := [(1, 8), (2, 8), (3, 8), (4, 8), (5, 8), (6, 7), (6, 8), (7, 8)]

def rep342 : Labels 9 := [(4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8), (6, 8), (7, 8)]

def rep343 : Labels 9 := [(4, 7), (4, 8), (5, 6), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]

def rep344 : Labels 9 := [(0, 8), (1, 8), (2, 8), (3, 8), (4, 8), (5, 8), (6, 8), (7, 8)]

def terminal9_336Input : List (Labels 9) := [rep336, rep337, rep338, rep339, rep340, rep341, rep342, rep343, rep344]
def terminal9_336Selected : List (Labels 9) := [rep344]
theorem terminal9_336_usable : TerminalCovers 8 terminal9_336Input terminal9_336Selected := by
  have checked : terminal9_336Input.filter (usableFast 8) = terminal9_336Selected := by
    have disconnected336 : ¬ (graphOf rep336).Connected :=
      disconnected_of_edge_cut rep336 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable336 : usableFast 8 rep336 = false :=
      unusable_of_disconnected rep336 disconnected336
    have disconnected337 : ¬ (graphOf rep337).Connected :=
      disconnected_of_edge_cut rep337 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable337 : usableFast 8 rep337 = false :=
      unusable_of_disconnected rep337 disconnected337
    have disconnected338 : ¬ (graphOf rep338).Connected :=
      disconnected_of_edge_cut rep338 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable338 : usableFast 8 rep338 = false :=
      unusable_of_disconnected rep338 disconnected338
    have disconnected339 : ¬ (graphOf rep339).Connected :=
      disconnected_of_edge_cut rep339 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable339 : usableFast 8 rep339 = false :=
      unusable_of_disconnected rep339 disconnected339
    have usable340 : usableFast 8 rep340 = false :=
      unusable_of_nonlocal rep340 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
    have disconnected341 : ¬ (graphOf rep341).Connected :=
      disconnected_of_edge_cut rep341 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable341 : usableFast 8 rep341 = false :=
      unusable_of_disconnected rep341 disconnected341
    have disconnected342 : ¬ (graphOf rep342).Connected :=
      disconnected_of_edge_cut rep342 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable342 : usableFast 8 rep342 = false :=
      unusable_of_disconnected rep342 disconnected342
    have disconnected343 : ¬ (graphOf rep343).Connected :=
      disconnected_of_edge_cut rep343 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable343 : usableFast 8 rep343 = false :=
      unusable_of_disconnected rep343 disconnected343
    have isConnected344 : (graphOf rep344).Connected :=
      connected_of_spanning rep344 0 [(0, 8), (8, 1), (8, 2), (8, 3), (8, 4), (8, 5), (8, 6), (8, 7)] (by decide +kernel)
    have usable344 : usableFast 8 rep344 = true :=
      usable_of_connected rep344 isConnected344 (by decide +kernel)
        (localFast_of_witness rep344 [1, 0, 3, 2, 5, 4, 7, 6, 8] (by decide +kernel))
    simp [terminal9_336Input, terminal9_336Selected, usable336, usable337, usable338, usable339, usable340, usable341, usable342, usable343, usable344]
  rw [← checked]
  exact terminalCovers_filter terminal9_336Input

end AndresRezan.ConnectedCensus.EightOrder9
