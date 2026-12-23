/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderNine/OrderNineTerminal128
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderNine/OrderNineTerminal128
   mirror-E: none(waiver:deficit-eight-mathematical-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.paper_deficit_eight; instance=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderNine/OrderNineTerminal128.terminal9_128_usable
   digest: The batch represents exactly the eligible graph isomorphism classes of its input. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.TerminalChecks

namespace AndresRezan.ConnectedCensus.EightOrder9

def rep128 : Labels 9 := [(0, 2), (1, 2), (3, 4), (3, 8), (4, 8), (5, 6), (5, 7), (6, 7)]

def rep129 : Labels 9 := [(0, 3), (1, 8), (2, 8), (3, 7), (4, 5), (4, 6), (5, 6), (7, 8)]

def rep130 : Labels 9 := [(0, 8), (1, 8), (2, 7), (3, 7), (4, 5), (4, 6), (5, 6), (7, 8)]

def rep131 : Labels 9 := [(0, 4), (1, 4), (2, 7), (3, 7), (5, 6), (5, 8), (6, 8), (7, 8)]

def rep132 : Labels 9 := [(0, 4), (1, 7), (2, 7), (3, 8), (4, 5), (5, 8), (6, 7), (6, 8)]

def rep133 : Labels 9 := [(0, 5), (1, 4), (2, 8), (3, 8), (4, 7), (5, 6), (6, 8), (7, 8)]

def rep134 : Labels 9 := [(0, 8), (1, 8), (2, 7), (3, 7), (4, 5), (4, 6), (5, 8), (6, 7)]

def rep135 : Labels 9 := [(0, 4), (1, 4), (2, 8), (3, 8), (5, 6), (5, 7), (6, 8), (7, 8)]

def rep136 : Labels 9 := [(0, 4), (1, 4), (2, 8), (3, 7), (5, 7), (5, 8), (6, 7), (6, 8)]

def rep137 : Labels 9 := [(0, 6), (1, 6), (2, 7), (3, 7), (4, 8), (5, 6), (5, 8), (7, 8)]

def rep138 : Labels 9 := [(0, 5), (1, 7), (2, 7), (3, 6), (4, 6), (5, 8), (6, 8), (7, 8)]

def rep139 : Labels 9 := [(0, 5), (1, 7), (2, 7), (3, 8), (4, 8), (5, 6), (6, 8), (7, 8)]

def rep140 : Labels 9 := [(0, 5), (1, 5), (2, 7), (3, 8), (4, 8), (6, 7), (6, 8), (7, 8)]

def rep141 : Labels 9 := [(0, 7), (1, 7), (2, 6), (3, 6), (4, 8), (5, 8), (6, 8), (7, 8)]

def rep142 : Labels 9 := [(0, 8), (1, 8), (2, 8), (3, 6), (3, 7), (4, 5), (4, 7), (5, 6)]

def rep143 : Labels 9 := [(0, 7), (1, 7), (2, 7), (3, 8), (4, 5), (4, 6), (5, 8), (6, 8)]

def terminal9_128Input : List (Labels 9) := [rep128, rep129, rep130, rep131, rep132, rep133, rep134, rep135, rep136, rep137, rep138, rep139, rep140, rep141, rep142, rep143]
def terminal9_128Selected : List (Labels 9) := [rep133, rep134, rep141]
theorem terminal9_128_usable : TerminalCovers 8 terminal9_128Input terminal9_128Selected := by
  have checked : terminal9_128Input.filter (usableFast 8) = terminal9_128Selected := by
    have disconnected128 : ¬ (graphOf rep128).Connected :=
      disconnected_of_edge_cut rep128 [0, 1, 2] 0 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable128 : usableFast 8 rep128 = false :=
      unusable_of_disconnected rep128 disconnected128
    have disconnected129 : ¬ (graphOf rep129).Connected :=
      disconnected_of_edge_cut rep129 [0, 1, 2, 3, 7, 8] 0 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable129 : usableFast 8 rep129 = false :=
      unusable_of_disconnected rep129 disconnected129
    have disconnected130 : ¬ (graphOf rep130).Connected :=
      disconnected_of_edge_cut rep130 [0, 1, 2, 3, 7, 8] 0 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable130 : usableFast 8 rep130 = false :=
      unusable_of_disconnected rep130 disconnected130
    have disconnected131 : ¬ (graphOf rep131).Connected :=
      disconnected_of_edge_cut rep131 [0, 1, 4] 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable131 : usableFast 8 rep131 = false :=
      unusable_of_disconnected rep131 disconnected131
    have usable132 : usableFast 8 rep132 = false :=
      unusable_of_nonlocal rep132 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
    have isConnected133 : (graphOf rep133).Connected :=
      connected_of_spanning rep133 0 [(0, 5), (5, 6), (6, 8), (8, 2), (8, 3), (8, 7), (7, 4), (4, 1)] (by decide +kernel)
    have usable133 : usableFast 8 rep133 = true :=
      usable_of_connected rep133 isConnected133 (by decide +kernel)
        (localFast_of_witness rep133 [1, 0, 3, 2, 5, 4, 7, 6, 8] (by decide +kernel))
    have isConnected134 : (graphOf rep134).Connected :=
      connected_of_spanning rep134 0 [(0, 8), (8, 1), (8, 5), (5, 4), (4, 6), (6, 7), (7, 2), (7, 3)] (by decide +kernel)
    have usable134 : usableFast 8 rep134 = true :=
      usable_of_connected rep134 isConnected134 (by decide +kernel)
        (localFast_of_witness rep134 [2, 3, 0, 1, 4, 6, 5, 8, 7] (by decide +kernel))
    have disconnected135 : ¬ (graphOf rep135).Connected :=
      disconnected_of_edge_cut rep135 [0, 1, 4] 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable135 : usableFast 8 rep135 = false :=
      unusable_of_disconnected rep135 disconnected135
    have disconnected136 : ¬ (graphOf rep136).Connected :=
      disconnected_of_edge_cut rep136 [0, 1, 4] 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable136 : usableFast 8 rep136 = false :=
      unusable_of_disconnected rep136 disconnected136
    have usable137 : usableFast 8 rep137 = false :=
      unusable_of_nonlocal rep137 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
    have usable138 : usableFast 8 rep138 = false :=
      unusable_of_nonlocal rep138 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
    have usable139 : usableFast 8 rep139 = false :=
      unusable_of_nonlocal rep139 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
    have disconnected140 : ¬ (graphOf rep140).Connected :=
      disconnected_of_edge_cut rep140 [0, 1, 5] 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable140 : usableFast 8 rep140 = false :=
      unusable_of_disconnected rep140 disconnected140
    have isConnected141 : (graphOf rep141).Connected :=
      connected_of_spanning rep141 0 [(0, 7), (7, 1), (7, 8), (8, 4), (8, 5), (8, 6), (6, 2), (6, 3)] (by decide +kernel)
    have usable141 : usableFast 8 rep141 = true :=
      usable_of_connected rep141 isConnected141 (by decide +kernel)
        (localFast_of_witness rep141 [2, 3, 0, 1, 5, 4, 7, 6, 8] (by decide +kernel))
    have disconnected142 : ¬ (graphOf rep142).Connected :=
      disconnected_of_edge_cut rep142 [0, 1, 2, 8] 0 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable142 : usableFast 8 rep142 = false :=
      unusable_of_disconnected rep142 disconnected142
    have disconnected143 : ¬ (graphOf rep143).Connected :=
      disconnected_of_edge_cut rep143 [0, 1, 2, 7] 0 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable143 : usableFast 8 rep143 = false :=
      unusable_of_disconnected rep143 disconnected143
    simp [terminal9_128Input, terminal9_128Selected, usable128, usable129, usable130, usable131, usable132, usable133, usable134, usable135, usable136, usable137, usable138, usable139, usable140, usable141, usable142, usable143]
  rw [← checked]
  exact terminalCovers_filter terminal9_128Input

end AndresRezan.ConnectedCensus.EightOrder9
