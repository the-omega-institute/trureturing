/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderNine/OrderNineTerminal032
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderNine/OrderNineTerminal032
   mirror-E: none(waiver:deficit-eight-mathematical-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.paper_deficit_eight; instance=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderNine/OrderNineTerminal032.terminal9_32_usable
   digest: The batch represents exactly the eligible graph isomorphism classes of its input. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.TerminalChecks

namespace AndresRezan.ConnectedCensus.EightOrder9

def rep32 : Labels 9 := [(0, 4), (1, 6), (2, 5), (3, 8), (4, 7), (5, 8), (6, 8), (7, 8)]

def rep33 : Labels 9 := [(0, 4), (1, 4), (2, 5), (3, 8), (5, 8), (6, 7), (6, 8), (7, 8)]

def rep34 : Labels 9 := [(0, 5), (1, 4), (2, 7), (3, 7), (4, 8), (5, 8), (6, 7), (6, 8)]

def rep35 : Labels 9 := [(0, 6), (1, 5), (2, 7), (3, 7), (4, 8), (5, 8), (6, 8), (7, 8)]

def rep36 : Labels 9 := [(0, 5), (1, 5), (2, 8), (3, 7), (4, 6), (6, 7), (6, 8), (7, 8)]

def rep37 : Labels 9 := [(0, 1), (2, 7), (2, 8), (3, 7), (3, 8), (4, 5), (4, 6), (5, 6)]

def rep38 : Labels 9 := [(0, 1), (2, 8), (3, 4), (3, 5), (4, 5), (6, 7), (6, 8), (7, 8)]

def rep39 : Labels 9 := [(0, 1), (2, 3), (3, 4), (4, 5), (5, 8), (6, 7), (6, 8), (7, 8)]

def rep40 : Labels 9 := [(0, 1), (2, 4), (3, 7), (4, 7), (5, 6), (5, 8), (6, 8), (7, 8)]

def rep41 : Labels 9 := [(0, 1), (2, 7), (2, 8), (3, 6), (3, 8), (4, 5), (4, 7), (5, 6)]

def rep42 : Labels 9 := [(0, 1), (2, 8), (3, 4), (3, 5), (4, 7), (5, 6), (6, 8), (7, 8)]

def rep43 : Labels 9 := [(0, 1), (2, 3), (3, 8), (4, 5), (4, 7), (5, 6), (6, 8), (7, 8)]

def rep44 : Labels 9 := [(0, 1), (2, 3), (3, 5), (4, 6), (4, 7), (5, 8), (6, 8), (7, 8)]

def rep45 : Labels 9 := [(0, 1), (2, 8), (3, 7), (4, 5), (4, 6), (5, 8), (6, 7), (7, 8)]

def rep46 : Labels 9 := [(0, 1), (2, 4), (3, 7), (4, 8), (5, 6), (5, 7), (6, 8), (7, 8)]

def rep47 : Labels 9 := [(0, 1), (2, 4), (3, 7), (4, 5), (5, 8), (6, 7), (6, 8), (7, 8)]

def terminal9_32Input : List (Labels 9) := [rep32, rep33, rep34, rep35, rep36, rep37, rep38, rep39, rep40, rep41, rep42, rep43, rep44, rep45, rep46, rep47]
def terminal9_32Selected : List (Labels 9) := []
theorem terminal9_32_usable : TerminalCovers 8 terminal9_32Input terminal9_32Selected := by
  have checked : terminal9_32Input.filter (usableFast 8) = terminal9_32Selected := by
    have usable32 : usableFast 8 rep32 = false :=
      unusable_of_nonlocal rep32 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
    have disconnected33 : ¬ (graphOf rep33).Connected :=
      disconnected_of_edge_cut rep33 [0, 1, 4] 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable33 : usableFast 8 rep33 = false :=
      unusable_of_disconnected rep33 disconnected33
    have usable34 : usableFast 8 rep34 = false :=
      unusable_of_nonlocal rep34 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
    have usable35 : usableFast 8 rep35 = false :=
      unusable_of_nonlocal rep35 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
    have disconnected36 : ¬ (graphOf rep36).Connected :=
      disconnected_of_edge_cut rep36 [0, 1, 5] 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable36 : usableFast 8 rep36 = false :=
      unusable_of_disconnected rep36 disconnected36
    have disconnected37 : ¬ (graphOf rep37).Connected :=
      disconnected_of_edge_cut rep37 [0, 1] 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable37 : usableFast 8 rep37 = false :=
      unusable_of_disconnected rep37 disconnected37
    have disconnected38 : ¬ (graphOf rep38).Connected :=
      disconnected_of_edge_cut rep38 [0, 1] 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable38 : usableFast 8 rep38 = false :=
      unusable_of_disconnected rep38 disconnected38
    have disconnected39 : ¬ (graphOf rep39).Connected :=
      disconnected_of_edge_cut rep39 [0, 1] 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable39 : usableFast 8 rep39 = false :=
      unusable_of_disconnected rep39 disconnected39
    have disconnected40 : ¬ (graphOf rep40).Connected :=
      disconnected_of_edge_cut rep40 [0, 1] 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable40 : usableFast 8 rep40 = false :=
      unusable_of_disconnected rep40 disconnected40
    have disconnected41 : ¬ (graphOf rep41).Connected :=
      disconnected_of_edge_cut rep41 [0, 1] 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable41 : usableFast 8 rep41 = false :=
      unusable_of_disconnected rep41 disconnected41
    have disconnected42 : ¬ (graphOf rep42).Connected :=
      disconnected_of_edge_cut rep42 [0, 1] 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable42 : usableFast 8 rep42 = false :=
      unusable_of_disconnected rep42 disconnected42
    have disconnected43 : ¬ (graphOf rep43).Connected :=
      disconnected_of_edge_cut rep43 [0, 1] 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable43 : usableFast 8 rep43 = false :=
      unusable_of_disconnected rep43 disconnected43
    have disconnected44 : ¬ (graphOf rep44).Connected :=
      disconnected_of_edge_cut rep44 [0, 1] 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable44 : usableFast 8 rep44 = false :=
      unusable_of_disconnected rep44 disconnected44
    have disconnected45 : ¬ (graphOf rep45).Connected :=
      disconnected_of_edge_cut rep45 [0, 1] 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable45 : usableFast 8 rep45 = false :=
      unusable_of_disconnected rep45 disconnected45
    have disconnected46 : ¬ (graphOf rep46).Connected :=
      disconnected_of_edge_cut rep46 [0, 1] 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable46 : usableFast 8 rep46 = false :=
      unusable_of_disconnected rep46 disconnected46
    have disconnected47 : ¬ (graphOf rep47).Connected :=
      disconnected_of_edge_cut rep47 [0, 1] 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable47 : usableFast 8 rep47 = false :=
      unusable_of_disconnected rep47 disconnected47
    simp [terminal9_32Input, terminal9_32Selected, usable32, usable33, usable34, usable35, usable36, usable37, usable38, usable39, usable40, usable41, usable42, usable43, usable44, usable45, usable46, usable47]
  rw [← checked]
  exact terminalCovers_filter terminal9_32Input

end AndresRezan.ConnectedCensus.EightOrder9
