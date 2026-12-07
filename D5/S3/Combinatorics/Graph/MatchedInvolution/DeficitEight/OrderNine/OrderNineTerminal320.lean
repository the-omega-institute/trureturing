/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderNine/OrderNineTerminal320
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderNine/OrderNineTerminal320
   mirror-E: none(waiver:deficit-eight-mathematical-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.paper_deficit_eight; instance=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderNine/OrderNineTerminal320.terminal9_320_usable
   digest: The batch represents exactly the eligible graph isomorphism classes of its input. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.TerminalChecks

namespace AndresRezan.ConnectedCensus.EightOrder9

def rep320 : Labels 9 := [(0, 7), (1, 7), (2, 8), (3, 8), (4, 8), (5, 8), (6, 7), (6, 8)]

def rep321 : Labels 9 := [(0, 8), (1, 8), (2, 8), (3, 7), (4, 7), (5, 7), (6, 7), (6, 8)]

def rep322 : Labels 9 := [(0, 7), (1, 7), (2, 7), (3, 8), (4, 8), (5, 8), (6, 8), (7, 8)]

def rep323 : Labels 9 := [(1, 7), (2, 8), (3, 8), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8)]

def rep324 : Labels 9 := [(1, 8), (2, 8), (3, 7), (4, 7), (5, 7), (5, 8), (6, 7), (6, 8)]

def rep325 : Labels 9 := [(1, 7), (2, 7), (3, 8), (4, 8), (5, 8), (6, 7), (6, 8), (7, 8)]

def rep326 : Labels 9 := [(0, 8), (1, 8), (2, 8), (3, 8), (4, 8), (5, 6), (5, 7), (6, 7)]

def rep327 : Labels 9 := [(0, 6), (1, 8), (2, 8), (3, 8), (4, 8), (5, 8), (6, 7), (7, 8)]

def rep328 : Labels 9 := [(0, 7), (1, 7), (2, 8), (3, 8), (4, 8), (5, 8), (6, 8), (7, 8)]

def rep329 : Labels 9 := [(1, 8), (2, 8), (3, 8), (4, 8), (5, 6), (5, 7), (6, 7), (7, 8)]

def rep330 : Labels 9 := [(1, 8), (2, 8), (3, 8), (4, 8), (5, 6), (5, 7), (6, 8), (7, 8)]

def rep331 : Labels 9 := [(1, 7), (2, 8), (3, 8), (4, 8), (5, 8), (6, 7), (6, 8), (7, 8)]

def rep332 : Labels 9 := [(2, 8), (3, 8), (4, 8), (5, 6), (5, 7), (6, 7), (6, 8), (7, 8)]

def rep333 : Labels 9 := [(2, 8), (3, 8), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8)]

def rep334 : Labels 9 := [(2, 8), (3, 8), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]

def rep335 : Labels 9 := [(2, 8), (3, 7), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8)]

def terminal9_320Input : List (Labels 9) := [rep320, rep321, rep322, rep323, rep324, rep325, rep326, rep327, rep328, rep329, rep330, rep331, rep332, rep333, rep334, rep335]
def terminal9_320Selected : List (Labels 9) := [rep321]
theorem terminal9_320_usable : TerminalCovers 8 terminal9_320Input terminal9_320Selected := by
  have checked : terminal9_320Input.filter (usableFast 8) = terminal9_320Selected := by
    have usable320 : usableFast 8 rep320 = false :=
      unusable_of_nonlocal rep320 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
    have isConnected321 : (graphOf rep321).Connected :=
      connected_of_spanning rep321 0 [(0, 8), (8, 1), (8, 2), (8, 6), (6, 7), (7, 3), (7, 4), (7, 5)] (by decide +kernel)
    have usable321 : usableFast 8 rep321 = true :=
      usable_of_connected rep321 isConnected321 (by decide +kernel)
        (localFast_of_witness rep321 [3, 4, 5, 0, 1, 2, 6, 8, 7] (by decide +kernel))
    have usable322 : usableFast 8 rep322 = false :=
      unusable_of_nonlocal rep322 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
    have disconnected323 : ¬ (graphOf rep323).Connected :=
      disconnected_of_edge_cut rep323 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable323 : usableFast 8 rep323 = false :=
      unusable_of_disconnected rep323 disconnected323
    have disconnected324 : ¬ (graphOf rep324).Connected :=
      disconnected_of_edge_cut rep324 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable324 : usableFast 8 rep324 = false :=
      unusable_of_disconnected rep324 disconnected324
    have disconnected325 : ¬ (graphOf rep325).Connected :=
      disconnected_of_edge_cut rep325 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable325 : usableFast 8 rep325 = false :=
      unusable_of_disconnected rep325 disconnected325
    have disconnected326 : ¬ (graphOf rep326).Connected :=
      disconnected_of_edge_cut rep326 [0, 1, 2, 3, 4, 8] 0 5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable326 : usableFast 8 rep326 = false :=
      unusable_of_disconnected rep326 disconnected326
    have usable327 : usableFast 8 rep327 = false :=
      unusable_of_nonlocal rep327 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
    have usable328 : usableFast 8 rep328 = false :=
      unusable_of_nonlocal rep328 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
    have disconnected329 : ¬ (graphOf rep329).Connected :=
      disconnected_of_edge_cut rep329 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable329 : usableFast 8 rep329 = false :=
      unusable_of_disconnected rep329 disconnected329
    have disconnected330 : ¬ (graphOf rep330).Connected :=
      disconnected_of_edge_cut rep330 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable330 : usableFast 8 rep330 = false :=
      unusable_of_disconnected rep330 disconnected330
    have disconnected331 : ¬ (graphOf rep331).Connected :=
      disconnected_of_edge_cut rep331 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable331 : usableFast 8 rep331 = false :=
      unusable_of_disconnected rep331 disconnected331
    have disconnected332 : ¬ (graphOf rep332).Connected :=
      disconnected_of_edge_cut rep332 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable332 : usableFast 8 rep332 = false :=
      unusable_of_disconnected rep332 disconnected332
    have disconnected333 : ¬ (graphOf rep333).Connected :=
      disconnected_of_edge_cut rep333 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable333 : usableFast 8 rep333 = false :=
      unusable_of_disconnected rep333 disconnected333
    have disconnected334 : ¬ (graphOf rep334).Connected :=
      disconnected_of_edge_cut rep334 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable334 : usableFast 8 rep334 = false :=
      unusable_of_disconnected rep334 disconnected334
    have disconnected335 : ¬ (graphOf rep335).Connected :=
      disconnected_of_edge_cut rep335 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable335 : usableFast 8 rep335 = false :=
      unusable_of_disconnected rep335 disconnected335
    simp [terminal9_320Input, terminal9_320Selected, usable320, usable321, usable322, usable323, usable324, usable325, usable326, usable327, usable328, usable329, usable330, usable331, usable332, usable333, usable334, usable335]
  rw [← checked]
  exact terminalCovers_filter terminal9_320Input

end AndresRezan.ConnectedCensus.EightOrder9
