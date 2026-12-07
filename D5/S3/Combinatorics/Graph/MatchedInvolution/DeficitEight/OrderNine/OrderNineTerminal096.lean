/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderNine/OrderNineTerminal096
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderNine/OrderNineTerminal096
   mirror-E: none(waiver:deficit-eight-mathematical-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.paper_deficit_eight; instance=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderNine/OrderNineTerminal096.terminal9_96_usable
   digest: The batch represents exactly the eligible graph isomorphism classes of its input. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.TerminalChecks

namespace AndresRezan.ConnectedCensus.EightOrder9

def rep96 : Labels 9 := [(1, 8), (2, 7), (3, 6), (3, 8), (4, 5), (4, 8), (5, 7), (6, 7)]

def rep97 : Labels 9 := [(1, 3), (2, 7), (3, 8), (4, 5), (4, 7), (5, 8), (6, 7), (6, 8)]

def rep98 : Labels 9 := [(1, 4), (2, 3), (3, 8), (4, 7), (5, 7), (5, 8), (6, 7), (6, 8)]

def rep99 : Labels 9 := [(1, 7), (2, 6), (3, 8), (4, 5), (4, 7), (5, 6), (6, 8), (7, 8)]

def rep100 : Labels 9 := [(1, 4), (2, 7), (3, 8), (4, 8), (5, 6), (5, 7), (6, 8), (7, 8)]

def rep101 : Labels 9 := [(1, 4), (2, 6), (3, 7), (4, 8), (5, 6), (5, 8), (6, 7), (7, 8)]

def rep102 : Labels 9 := [(1, 4), (2, 7), (3, 6), (4, 5), (5, 8), (6, 7), (6, 8), (7, 8)]

def rep103 : Labels 9 := [(1, 4), (2, 5), (3, 8), (4, 7), (5, 8), (6, 7), (6, 8), (7, 8)]

def rep104 : Labels 9 := [(1, 8), (2, 7), (3, 6), (4, 5), (5, 7), (5, 8), (6, 7), (6, 8)]

def rep105 : Labels 9 := [(1, 5), (2, 7), (3, 6), (4, 8), (5, 8), (6, 7), (6, 8), (7, 8)]

def rep106 : Labels 9 := [(1, 4), (2, 3), (3, 7), (4, 7), (5, 6), (5, 8), (6, 8), (7, 8)]

def rep107 : Labels 9 := [(1, 4), (2, 3), (3, 8), (4, 8), (5, 6), (5, 7), (6, 8), (7, 8)]

def rep108 : Labels 9 := [(1, 3), (2, 4), (3, 5), (4, 8), (5, 8), (6, 7), (6, 8), (7, 8)]

def rep109 : Labels 9 := [(1, 5), (2, 4), (3, 7), (4, 8), (5, 8), (6, 7), (6, 8), (7, 8)]

def rep110 : Labels 9 := [(1, 5), (2, 4), (3, 6), (4, 8), (5, 7), (6, 7), (6, 8), (7, 8)]

def rep111 : Labels 9 := [(1, 2), (3, 4), (3, 5), (4, 8), (5, 7), (6, 7), (6, 8), (7, 8)]

def terminal9_96Input : List (Labels 9) := [rep96, rep97, rep98, rep99, rep100, rep101, rep102, rep103, rep104, rep105, rep106, rep107, rep108, rep109, rep110, rep111]
def terminal9_96Selected : List (Labels 9) := []
theorem terminal9_96_usable : TerminalCovers 8 terminal9_96Input terminal9_96Selected := by
  have checked : terminal9_96Input.filter (usableFast 8) = terminal9_96Selected := by
    have disconnected96 : ¬ (graphOf rep96).Connected :=
      disconnected_of_edge_cut rep96 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable96 : usableFast 8 rep96 = false :=
      unusable_of_disconnected rep96 disconnected96
    have disconnected97 : ¬ (graphOf rep97).Connected :=
      disconnected_of_edge_cut rep97 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable97 : usableFast 8 rep97 = false :=
      unusable_of_disconnected rep97 disconnected97
    have disconnected98 : ¬ (graphOf rep98).Connected :=
      disconnected_of_edge_cut rep98 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable98 : usableFast 8 rep98 = false :=
      unusable_of_disconnected rep98 disconnected98
    have disconnected99 : ¬ (graphOf rep99).Connected :=
      disconnected_of_edge_cut rep99 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable99 : usableFast 8 rep99 = false :=
      unusable_of_disconnected rep99 disconnected99
    have disconnected100 : ¬ (graphOf rep100).Connected :=
      disconnected_of_edge_cut rep100 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable100 : usableFast 8 rep100 = false :=
      unusable_of_disconnected rep100 disconnected100
    have disconnected101 : ¬ (graphOf rep101).Connected :=
      disconnected_of_edge_cut rep101 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable101 : usableFast 8 rep101 = false :=
      unusable_of_disconnected rep101 disconnected101
    have disconnected102 : ¬ (graphOf rep102).Connected :=
      disconnected_of_edge_cut rep102 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable102 : usableFast 8 rep102 = false :=
      unusable_of_disconnected rep102 disconnected102
    have disconnected103 : ¬ (graphOf rep103).Connected :=
      disconnected_of_edge_cut rep103 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable103 : usableFast 8 rep103 = false :=
      unusable_of_disconnected rep103 disconnected103
    have disconnected104 : ¬ (graphOf rep104).Connected :=
      disconnected_of_edge_cut rep104 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable104 : usableFast 8 rep104 = false :=
      unusable_of_disconnected rep104 disconnected104
    have disconnected105 : ¬ (graphOf rep105).Connected :=
      disconnected_of_edge_cut rep105 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable105 : usableFast 8 rep105 = false :=
      unusable_of_disconnected rep105 disconnected105
    have disconnected106 : ¬ (graphOf rep106).Connected :=
      disconnected_of_edge_cut rep106 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable106 : usableFast 8 rep106 = false :=
      unusable_of_disconnected rep106 disconnected106
    have disconnected107 : ¬ (graphOf rep107).Connected :=
      disconnected_of_edge_cut rep107 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable107 : usableFast 8 rep107 = false :=
      unusable_of_disconnected rep107 disconnected107
    have disconnected108 : ¬ (graphOf rep108).Connected :=
      disconnected_of_edge_cut rep108 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable108 : usableFast 8 rep108 = false :=
      unusable_of_disconnected rep108 disconnected108
    have disconnected109 : ¬ (graphOf rep109).Connected :=
      disconnected_of_edge_cut rep109 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable109 : usableFast 8 rep109 = false :=
      unusable_of_disconnected rep109 disconnected109
    have disconnected110 : ¬ (graphOf rep110).Connected :=
      disconnected_of_edge_cut rep110 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable110 : usableFast 8 rep110 = false :=
      unusable_of_disconnected rep110 disconnected110
    have disconnected111 : ¬ (graphOf rep111).Connected :=
      disconnected_of_edge_cut rep111 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable111 : usableFast 8 rep111 = false :=
      unusable_of_disconnected rep111 disconnected111
    simp [terminal9_96Input, terminal9_96Selected, usable96, usable97, usable98, usable99, usable100, usable101, usable102, usable103, usable104, usable105, usable106, usable107, usable108, usable109, usable110, usable111]
  rw [← checked]
  exact terminalCovers_filter terminal9_96Input

end AndresRezan.ConnectedCensus.EightOrder9
