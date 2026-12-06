/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderNine/OrderNineTerminal144
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderNine/OrderNineTerminal144
   mirror-E: none(waiver:deficit-eight-mathematical-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.paper_deficit_eight; instance=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderNine/OrderNineTerminal144.terminal9_144_usable
   digest: The batch represents exactly the eligible graph isomorphism classes of its input. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.TerminalChecks

namespace AndresRezan.ConnectedCensus.EightOrder9

def rep144 : Labels 9 := [(0, 4), (1, 7), (2, 7), (3, 7), (4, 8), (5, 6), (5, 8), (6, 8)]

def rep145 : Labels 9 := [(0, 4), (1, 8), (2, 8), (3, 8), (4, 5), (5, 6), (6, 7), (7, 8)]

def rep146 : Labels 9 := [(0, 6), (1, 6), (2, 6), (3, 8), (4, 7), (5, 7), (5, 8), (7, 8)]

def rep147 : Labels 9 := [(0, 5), (1, 7), (2, 8), (3, 8), (4, 8), (5, 6), (6, 7), (7, 8)]

def rep148 : Labels 9 := [(0, 6), (1, 5), (2, 8), (3, 8), (4, 8), (5, 7), (6, 7), (7, 8)]

def rep149 : Labels 9 := [(0, 7), (1, 7), (2, 8), (3, 8), (4, 8), (5, 6), (5, 7), (6, 8)]

def rep150 : Labels 9 := [(0, 7), (1, 7), (2, 7), (3, 8), (4, 8), (5, 6), (5, 8), (6, 8)]

def rep151 : Labels 9 := [(0, 5), (1, 7), (2, 7), (3, 8), (4, 8), (5, 8), (6, 7), (6, 8)]

def rep152 : Labels 9 := [(0, 5), (1, 7), (2, 8), (3, 8), (4, 8), (5, 7), (6, 7), (6, 8)]

def rep153 : Labels 9 := [(0, 6), (1, 6), (2, 7), (3, 8), (4, 8), (5, 8), (6, 7), (7, 8)]

def rep154 : Labels 9 := [(0, 6), (1, 7), (2, 7), (3, 7), (4, 8), (5, 8), (6, 8), (7, 8)]

def rep155 : Labels 9 := [(0, 4), (1, 8), (2, 8), (3, 8), (4, 8), (5, 6), (5, 7), (6, 7)]

def rep156 : Labels 9 := [(0, 5), (1, 6), (2, 8), (3, 8), (4, 8), (5, 7), (6, 8), (7, 8)]

def rep157 : Labels 9 := [(0, 5), (1, 5), (2, 8), (3, 8), (4, 8), (6, 7), (6, 8), (7, 8)]

def rep158 : Labels 9 := [(0, 6), (1, 7), (2, 7), (3, 8), (4, 8), (5, 8), (6, 8), (7, 8)]

def rep159 : Labels 9 := [(0, 1), (2, 8), (3, 8), (4, 8), (5, 6), (5, 7), (6, 7), (7, 8)]

def terminal9_144Input : List (Labels 9) := [rep144, rep145, rep146, rep147, rep148, rep149, rep150, rep151, rep152, rep153, rep154, rep155, rep156, rep157, rep158, rep159]
def terminal9_144Selected : List (Labels 9) := []
theorem terminal9_144_usable : TerminalCovers 8 terminal9_144Input terminal9_144Selected := by
  have checked : terminal9_144Input.filter (usableFast 8) = terminal9_144Selected := by
    have disconnected144 : ¬ (graphOf rep144).Connected :=
      disconnected_of_edge_cut rep144 [0, 4, 5, 6, 8] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable144 : usableFast 8 rep144 = false :=
      unusable_of_disconnected rep144 disconnected144
    have usable145 : usableFast 8 rep145 = false :=
      unusable_of_nonlocal rep145 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
    have disconnected146 : ¬ (graphOf rep146).Connected :=
      disconnected_of_edge_cut rep146 [0, 1, 2, 6] 0 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable146 : usableFast 8 rep146 = false :=
      unusable_of_disconnected rep146 disconnected146
    have usable147 : usableFast 8 rep147 = false :=
      unusable_of_nonlocal rep147 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
    have usable148 : usableFast 8 rep148 = false :=
      unusable_of_nonlocal rep148 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
    have usable149 : usableFast 8 rep149 = false :=
      unusable_of_nonlocal rep149 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
    have disconnected150 : ¬ (graphOf rep150).Connected :=
      disconnected_of_edge_cut rep150 [0, 1, 2, 7] 0 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable150 : usableFast 8 rep150 = false :=
      unusable_of_disconnected rep150 disconnected150
    have usable151 : usableFast 8 rep151 = false :=
      unusable_of_nonlocal rep151 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
    have usable152 : usableFast 8 rep152 = false :=
      unusable_of_nonlocal rep152 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
    have usable153 : usableFast 8 rep153 = false :=
      unusable_of_nonlocal rep153 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
    have usable154 : usableFast 8 rep154 = false :=
      unusable_of_nonlocal rep154 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
    have disconnected155 : ¬ (graphOf rep155).Connected :=
      disconnected_of_edge_cut rep155 [0, 1, 2, 3, 4, 8] 0 5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable155 : usableFast 8 rep155 = false :=
      unusable_of_disconnected rep155 disconnected155
    have usable156 : usableFast 8 rep156 = false :=
      unusable_of_nonlocal rep156 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
    have disconnected157 : ¬ (graphOf rep157).Connected :=
      disconnected_of_edge_cut rep157 [0, 1, 5] 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable157 : usableFast 8 rep157 = false :=
      unusable_of_disconnected rep157 disconnected157
    have usable158 : usableFast 8 rep158 = false :=
      unusable_of_nonlocal rep158 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
    have disconnected159 : ¬ (graphOf rep159).Connected :=
      disconnected_of_edge_cut rep159 [0, 1] 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable159 : usableFast 8 rep159 = false :=
      unusable_of_disconnected rep159 disconnected159
    simp [terminal9_144Input, terminal9_144Selected, usable144, usable145, usable146, usable147, usable148, usable149, usable150, usable151, usable152, usable153, usable154, usable155, usable156, usable157, usable158, usable159]
  rw [← checked]
  exact terminalCovers_filter terminal9_144Input

end AndresRezan.ConnectedCensus.EightOrder9
