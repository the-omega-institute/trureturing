/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderNine/OrderNineTerminal000
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderNine/OrderNineTerminal000
   mirror-E: none(waiver:deficit-eight-mathematical-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.paper_deficit_eight; instance=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderNine/OrderNineTerminal000.terminal9_0_usable
   digest: The batch represents exactly the eligible graph isomorphism classes of its input. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.TerminalChecks

namespace AndresRezan.ConnectedCensus.EightOrder9

def rep0 : Labels 9 := [(0, 3), (1, 2), (2, 4), (3, 4), (5, 7), (5, 8), (6, 7), (6, 8)]

def rep1 : Labels 9 := [(0, 3), (1, 2), (2, 5), (3, 4), (4, 7), (5, 6), (6, 8), (7, 8)]

def rep2 : Labels 9 := [(0, 4), (1, 3), (2, 8), (3, 5), (4, 5), (6, 7), (6, 8), (7, 8)]

def rep3 : Labels 9 := [(0, 3), (1, 4), (2, 8), (3, 5), (4, 6), (5, 7), (6, 8), (7, 8)]

def rep4 : Labels 9 := [(0, 3), (1, 5), (2, 4), (3, 6), (4, 8), (5, 8), (6, 7), (7, 8)]

def rep5 : Labels 9 := [(0, 3), (1, 2), (2, 3), (4, 7), (4, 8), (5, 6), (5, 8), (6, 7)]

def rep6 : Labels 9 := [(0, 3), (1, 4), (2, 8), (3, 5), (4, 8), (5, 6), (6, 7), (7, 8)]

def rep7 : Labels 9 := [(0, 4), (1, 3), (2, 8), (3, 4), (5, 6), (5, 7), (6, 8), (7, 8)]

def rep8 : Labels 9 := [(0, 4), (1, 3), (2, 5), (3, 4), (5, 8), (6, 7), (6, 8), (7, 8)]

def rep9 : Labels 9 := [(0, 4), (1, 5), (2, 7), (3, 8), (4, 6), (5, 7), (6, 8), (7, 8)]

def rep10 : Labels 9 := [(0, 4), (1, 6), (2, 5), (3, 7), (4, 7), (5, 8), (6, 8), (7, 8)]

def rep11 : Labels 9 := [(0, 5), (1, 4), (2, 8), (3, 7), (4, 5), (6, 7), (6, 8), (7, 8)]

def rep12 : Labels 9 := [(0, 3), (1, 2), (2, 5), (3, 4), (4, 5), (6, 7), (6, 8), (7, 8)]

def rep13 : Labels 9 := [(0, 4), (1, 3), (2, 5), (3, 7), (4, 6), (5, 8), (6, 8), (7, 8)]

def rep14 : Labels 9 := [(0, 2), (1, 2), (3, 7), (3, 8), (4, 6), (4, 8), (5, 6), (5, 7)]

def rep15 : Labels 9 := [(0, 3), (1, 8), (2, 8), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8)]

def terminal9_0Input : List (Labels 9) := [rep0, rep1, rep2, rep3, rep4, rep5, rep6, rep7, rep8, rep9, rep10, rep11, rep12, rep13, rep14, rep15]
def terminal9_0Selected : List (Labels 9) := [rep1]
theorem terminal9_0_usable : TerminalCovers 8 terminal9_0Input terminal9_0Selected := by
  have checked : terminal9_0Input.filter (usableFast 8) = terminal9_0Selected := by
    have disconnected0 : ¬ (graphOf rep0).Connected :=
      disconnected_of_edge_cut rep0 [0, 1, 2, 3, 4] 0 5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable0 : usableFast 8 rep0 = false :=
      unusable_of_disconnected rep0 disconnected0
    have isConnected1 : (graphOf rep1).Connected :=
      connected_of_spanning rep1 0 [(0, 3), (3, 4), (4, 7), (7, 8), (8, 6), (6, 5), (5, 2), (2, 1)] (by decide +kernel)
    have usable1 : usableFast 8 rep1 = true :=
      usable_of_connected rep1 isConnected1 (by decide +kernel)
        (localFast_of_witness rep1 [1, 0, 3, 2, 5, 4, 7, 6, 8] (by decide +kernel))
    have disconnected2 : ¬ (graphOf rep2).Connected :=
      disconnected_of_edge_cut rep2 [0, 1, 3, 4, 5] 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable2 : usableFast 8 rep2 = false :=
      unusable_of_disconnected rep2 disconnected2
    have usable3 : usableFast 8 rep3 = false :=
      unusable_of_nonlocal rep3 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
    have usable4 : usableFast 8 rep4 = false :=
      unusable_of_nonlocal rep4 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
    have disconnected5 : ¬ (graphOf rep5).Connected :=
      disconnected_of_edge_cut rep5 [0, 1, 2, 3] 0 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable5 : usableFast 8 rep5 = false :=
      unusable_of_disconnected rep5 disconnected5
    have usable6 : usableFast 8 rep6 = false :=
      unusable_of_nonlocal rep6 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
    have disconnected7 : ¬ (graphOf rep7).Connected :=
      disconnected_of_edge_cut rep7 [0, 1, 3, 4] 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable7 : usableFast 8 rep7 = false :=
      unusable_of_disconnected rep7 disconnected7
    have disconnected8 : ¬ (graphOf rep8).Connected :=
      disconnected_of_edge_cut rep8 [0, 1, 3, 4] 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable8 : usableFast 8 rep8 = false :=
      unusable_of_disconnected rep8 disconnected8
    have usable9 : usableFast 8 rep9 = false :=
      unusable_of_nonlocal rep9 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
    have usable10 : usableFast 8 rep10 = false :=
      unusable_of_nonlocal rep10 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
    have disconnected11 : ¬ (graphOf rep11).Connected :=
      disconnected_of_edge_cut rep11 [0, 1, 4, 5] 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable11 : usableFast 8 rep11 = false :=
      unusable_of_disconnected rep11 disconnected11
    have disconnected12 : ¬ (graphOf rep12).Connected :=
      disconnected_of_edge_cut rep12 [0, 1, 2, 3, 4, 5] 0 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable12 : usableFast 8 rep12 = false :=
      unusable_of_disconnected rep12 disconnected12
    have usable13 : usableFast 8 rep13 = false :=
      unusable_of_nonlocal rep13 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
    have disconnected14 : ¬ (graphOf rep14).Connected :=
      disconnected_of_edge_cut rep14 [0, 1, 2] 0 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable14 : usableFast 8 rep14 = false :=
      unusable_of_disconnected rep14 disconnected14
    have usable15 : usableFast 8 rep15 = false :=
      unusable_of_nonlocal rep15 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
    simp [terminal9_0Input, terminal9_0Selected, usable0, usable1, usable2, usable3, usable4, usable5, usable6, usable7, usable8, usable9, usable10, usable11, usable12, usable13, usable14, usable15]
  rw [← checked]
  exact terminalCovers_filter terminal9_0Input

end AndresRezan.ConnectedCensus.EightOrder9
