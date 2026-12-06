/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderNine/OrderNineTerminal064
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderNine/OrderNineTerminal064
   mirror-E: none(waiver:deficit-eight-mathematical-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.paper_deficit_eight; instance=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderNine/OrderNineTerminal064.terminal9_64_usable
   digest: The batch represents exactly the eligible graph isomorphism classes of its input. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.TerminalChecks

namespace AndresRezan.ConnectedCensus.EightOrder9

def rep64 : Labels 9 := [(0, 1), (2, 7), (3, 6), (4, 8), (5, 8), (6, 7), (6, 8), (7, 8)]

def rep65 : Labels 9 := [(0, 7), (1, 6), (2, 5), (3, 4), (4, 8), (5, 8), (6, 8), (7, 8)]

def rep66 : Labels 9 := [(0, 1), (2, 5), (3, 4), (4, 8), (5, 8), (6, 7), (6, 8), (7, 8)]

def rep67 : Labels 9 := [(0, 3), (1, 2), (4, 5), (4, 8), (5, 7), (6, 7), (6, 8), (7, 8)]

def rep68 : Labels 9 := [(0, 3), (1, 2), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8)]

def rep69 : Labels 9 := [(0, 3), (1, 2), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]

def rep70 : Labels 9 := [(0, 3), (1, 2), (4, 6), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]

def rep71 : Labels 9 := [(0, 3), (1, 2), (4, 7), (4, 8), (5, 6), (5, 8), (6, 8), (7, 8)]

def rep72 : Labels 9 := [(0, 7), (1, 6), (2, 5), (3, 8), (4, 8), (5, 8), (6, 8), (7, 8)]

def rep73 : Labels 9 := [(0, 1), (2, 5), (3, 8), (4, 8), (5, 8), (6, 7), (6, 8), (7, 8)]

def rep74 : Labels 9 := [(1, 7), (1, 8), (2, 6), (2, 8), (3, 5), (3, 7), (4, 5), (4, 6)]

def rep75 : Labels 9 := [(1, 8), (2, 3), (2, 5), (3, 4), (4, 7), (5, 6), (6, 8), (7, 8)]

def rep76 : Labels 9 := [(1, 2), (2, 3), (3, 4), (4, 5), (5, 8), (6, 7), (6, 8), (7, 8)]

def rep77 : Labels 9 := [(1, 2), (2, 8), (3, 4), (3, 5), (4, 7), (5, 6), (6, 8), (7, 8)]

def rep78 : Labels 9 := [(1, 2), (2, 5), (3, 4), (3, 7), (4, 6), (5, 8), (6, 8), (7, 8)]

def rep79 : Labels 9 := [(1, 2), (2, 3), (3, 5), (4, 6), (4, 7), (5, 8), (6, 8), (7, 8)]

def terminal9_64Input : List (Labels 9) := [rep64, rep65, rep66, rep67, rep68, rep69, rep70, rep71, rep72, rep73, rep74, rep75, rep76, rep77, rep78, rep79]
def terminal9_64Selected : List (Labels 9) := [rep65]
theorem terminal9_64_usable : TerminalCovers 8 terminal9_64Input terminal9_64Selected := by
  have checked : terminal9_64Input.filter (usableFast 8) = terminal9_64Selected := by
    have disconnected64 : ¬ (graphOf rep64).Connected :=
      disconnected_of_edge_cut rep64 [0, 1] 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable64 : usableFast 8 rep64 = false :=
      unusable_of_disconnected rep64 disconnected64
    have isConnected65 : (graphOf rep65).Connected :=
      connected_of_spanning rep65 0 [(0, 7), (7, 8), (8, 4), (8, 5), (8, 6), (4, 3), (5, 2), (6, 1)] (by decide +kernel)
    have usable65 : usableFast 8 rep65 = true :=
      usable_of_connected rep65 isConnected65 (by decide +kernel)
        (localFast_of_witness rep65 [1, 0, 3, 2, 5, 4, 7, 6, 8] (by decide +kernel))
    have disconnected66 : ¬ (graphOf rep66).Connected :=
      disconnected_of_edge_cut rep66 [0, 1] 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable66 : usableFast 8 rep66 = false :=
      unusable_of_disconnected rep66 disconnected66
    have disconnected67 : ¬ (graphOf rep67).Connected :=
      disconnected_of_edge_cut rep67 [0, 3] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable67 : usableFast 8 rep67 = false :=
      unusable_of_disconnected rep67 disconnected67
    have disconnected68 : ¬ (graphOf rep68).Connected :=
      disconnected_of_edge_cut rep68 [0, 3] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable68 : usableFast 8 rep68 = false :=
      unusable_of_disconnected rep68 disconnected68
    have disconnected69 : ¬ (graphOf rep69).Connected :=
      disconnected_of_edge_cut rep69 [0, 3] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable69 : usableFast 8 rep69 = false :=
      unusable_of_disconnected rep69 disconnected69
    have disconnected70 : ¬ (graphOf rep70).Connected :=
      disconnected_of_edge_cut rep70 [0, 3] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable70 : usableFast 8 rep70 = false :=
      unusable_of_disconnected rep70 disconnected70
    have disconnected71 : ¬ (graphOf rep71).Connected :=
      disconnected_of_edge_cut rep71 [0, 3] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable71 : usableFast 8 rep71 = false :=
      unusable_of_disconnected rep71 disconnected71
    have usable72 : usableFast 8 rep72 = false :=
      unusable_of_nonlocal rep72 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
    have disconnected73 : ¬ (graphOf rep73).Connected :=
      disconnected_of_edge_cut rep73 [0, 1] 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable73 : usableFast 8 rep73 = false :=
      unusable_of_disconnected rep73 disconnected73
    have disconnected74 : ¬ (graphOf rep74).Connected :=
      disconnected_of_edge_cut rep74 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable74 : usableFast 8 rep74 = false :=
      unusable_of_disconnected rep74 disconnected74
    have disconnected75 : ¬ (graphOf rep75).Connected :=
      disconnected_of_edge_cut rep75 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable75 : usableFast 8 rep75 = false :=
      unusable_of_disconnected rep75 disconnected75
    have disconnected76 : ¬ (graphOf rep76).Connected :=
      disconnected_of_edge_cut rep76 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable76 : usableFast 8 rep76 = false :=
      unusable_of_disconnected rep76 disconnected76
    have disconnected77 : ¬ (graphOf rep77).Connected :=
      disconnected_of_edge_cut rep77 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable77 : usableFast 8 rep77 = false :=
      unusable_of_disconnected rep77 disconnected77
    have disconnected78 : ¬ (graphOf rep78).Connected :=
      disconnected_of_edge_cut rep78 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable78 : usableFast 8 rep78 = false :=
      unusable_of_disconnected rep78 disconnected78
    have disconnected79 : ¬ (graphOf rep79).Connected :=
      disconnected_of_edge_cut rep79 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable79 : usableFast 8 rep79 = false :=
      unusable_of_disconnected rep79 disconnected79
    simp [terminal9_64Input, terminal9_64Selected, usable64, usable65, usable66, usable67, usable68, usable69, usable70, usable71, usable72, usable73, usable74, usable75, usable76, usable77, usable78, usable79]
  rw [← checked]
  exact terminalCovers_filter terminal9_64Input

end AndresRezan.ConnectedCensus.EightOrder9
