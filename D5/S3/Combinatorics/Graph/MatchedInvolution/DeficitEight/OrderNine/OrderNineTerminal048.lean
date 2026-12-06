/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderNine/OrderNineTerminal048
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderNine/OrderNineTerminal048
   mirror-E: none(waiver:deficit-eight-mathematical-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.paper_deficit_eight; instance=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderNine/OrderNineTerminal048.terminal9_48_usable
   digest: The batch represents exactly the eligible graph isomorphism classes of its input. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.TerminalChecks

namespace AndresRezan.ConnectedCensus.EightOrder9

def rep48 : Labels 9 := [(0, 1), (2, 5), (3, 4), (4, 8), (5, 7), (6, 7), (6, 8), (7, 8)]

def rep49 : Labels 9 := [(0, 1), (2, 4), (3, 8), (4, 8), (5, 6), (5, 7), (6, 8), (7, 8)]

def rep50 : Labels 9 := [(0, 1), (2, 8), (3, 7), (4, 5), (4, 8), (5, 7), (6, 7), (6, 8)]

def rep51 : Labels 9 := [(0, 1), (2, 4), (3, 8), (4, 5), (5, 8), (6, 7), (6, 8), (7, 8)]

def rep52 : Labels 9 := [(0, 1), (2, 4), (3, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8)]

def rep53 : Labels 9 := [(0, 1), (2, 7), (3, 6), (4, 8), (5, 6), (5, 7), (6, 8), (7, 8)]

def rep54 : Labels 9 := [(0, 1), (2, 5), (3, 7), (4, 8), (5, 8), (6, 7), (6, 8), (7, 8)]

def rep55 : Labels 9 := [(0, 1), (2, 5), (3, 7), (4, 6), (5, 8), (6, 7), (6, 8), (7, 8)]

def rep56 : Labels 9 := [(0, 1), (2, 7), (3, 7), (4, 5), (4, 6), (5, 8), (6, 8), (7, 8)]

def rep57 : Labels 9 := [(0, 1), (2, 4), (3, 4), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]

def rep58 : Labels 9 := [(0, 1), (2, 7), (3, 7), (4, 5), (4, 8), (5, 8), (6, 7), (6, 8)]

def rep59 : Labels 9 := [(0, 1), (2, 8), (3, 8), (4, 5), (4, 7), (5, 6), (6, 8), (7, 8)]

def rep60 : Labels 9 := [(0, 1), (2, 6), (3, 6), (4, 7), (5, 7), (5, 8), (6, 8), (7, 8)]

def rep61 : Labels 9 := [(0, 1), (2, 7), (3, 8), (4, 8), (5, 6), (5, 7), (6, 8), (7, 8)]

def rep62 : Labels 9 := [(0, 1), (2, 5), (3, 8), (4, 8), (5, 7), (6, 7), (6, 8), (7, 8)]

def rep63 : Labels 9 := [(0, 1), (2, 7), (3, 7), (4, 8), (5, 6), (5, 8), (6, 8), (7, 8)]

def terminal9_48Input : List (Labels 9) := [rep48, rep49, rep50, rep51, rep52, rep53, rep54, rep55, rep56, rep57, rep58, rep59, rep60, rep61, rep62, rep63]
def terminal9_48Selected : List (Labels 9) := []
theorem terminal9_48_usable : TerminalCovers 8 terminal9_48Input terminal9_48Selected := by
  have checked : terminal9_48Input.filter (usableFast 8) = terminal9_48Selected := by
    have disconnected48 : ¬ (graphOf rep48).Connected :=
      disconnected_of_edge_cut rep48 [0, 1] 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable48 : usableFast 8 rep48 = false :=
      unusable_of_disconnected rep48 disconnected48
    have disconnected49 : ¬ (graphOf rep49).Connected :=
      disconnected_of_edge_cut rep49 [0, 1] 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable49 : usableFast 8 rep49 = false :=
      unusable_of_disconnected rep49 disconnected49
    have disconnected50 : ¬ (graphOf rep50).Connected :=
      disconnected_of_edge_cut rep50 [0, 1] 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable50 : usableFast 8 rep50 = false :=
      unusable_of_disconnected rep50 disconnected50
    have disconnected51 : ¬ (graphOf rep51).Connected :=
      disconnected_of_edge_cut rep51 [0, 1] 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable51 : usableFast 8 rep51 = false :=
      unusable_of_disconnected rep51 disconnected51
    have disconnected52 : ¬ (graphOf rep52).Connected :=
      disconnected_of_edge_cut rep52 [0, 1] 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable52 : usableFast 8 rep52 = false :=
      unusable_of_disconnected rep52 disconnected52
    have disconnected53 : ¬ (graphOf rep53).Connected :=
      disconnected_of_edge_cut rep53 [0, 1] 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable53 : usableFast 8 rep53 = false :=
      unusable_of_disconnected rep53 disconnected53
    have disconnected54 : ¬ (graphOf rep54).Connected :=
      disconnected_of_edge_cut rep54 [0, 1] 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable54 : usableFast 8 rep54 = false :=
      unusable_of_disconnected rep54 disconnected54
    have disconnected55 : ¬ (graphOf rep55).Connected :=
      disconnected_of_edge_cut rep55 [0, 1] 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable55 : usableFast 8 rep55 = false :=
      unusable_of_disconnected rep55 disconnected55
    have disconnected56 : ¬ (graphOf rep56).Connected :=
      disconnected_of_edge_cut rep56 [0, 1] 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable56 : usableFast 8 rep56 = false :=
      unusable_of_disconnected rep56 disconnected56
    have disconnected57 : ¬ (graphOf rep57).Connected :=
      disconnected_of_edge_cut rep57 [0, 1] 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable57 : usableFast 8 rep57 = false :=
      unusable_of_disconnected rep57 disconnected57
    have disconnected58 : ¬ (graphOf rep58).Connected :=
      disconnected_of_edge_cut rep58 [0, 1] 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable58 : usableFast 8 rep58 = false :=
      unusable_of_disconnected rep58 disconnected58
    have disconnected59 : ¬ (graphOf rep59).Connected :=
      disconnected_of_edge_cut rep59 [0, 1] 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable59 : usableFast 8 rep59 = false :=
      unusable_of_disconnected rep59 disconnected59
    have disconnected60 : ¬ (graphOf rep60).Connected :=
      disconnected_of_edge_cut rep60 [0, 1] 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable60 : usableFast 8 rep60 = false :=
      unusable_of_disconnected rep60 disconnected60
    have disconnected61 : ¬ (graphOf rep61).Connected :=
      disconnected_of_edge_cut rep61 [0, 1] 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable61 : usableFast 8 rep61 = false :=
      unusable_of_disconnected rep61 disconnected61
    have disconnected62 : ¬ (graphOf rep62).Connected :=
      disconnected_of_edge_cut rep62 [0, 1] 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable62 : usableFast 8 rep62 = false :=
      unusable_of_disconnected rep62 disconnected62
    have disconnected63 : ¬ (graphOf rep63).Connected :=
      disconnected_of_edge_cut rep63 [0, 1] 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable63 : usableFast 8 rep63 = false :=
      unusable_of_disconnected rep63 disconnected63
    simp [terminal9_48Input, terminal9_48Selected, usable48, usable49, usable50, usable51, usable52, usable53, usable54, usable55, usable56, usable57, usable58, usable59, usable60, usable61, usable62, usable63]
  rw [← checked]
  exact terminalCovers_filter terminal9_48Input

end AndresRezan.ConnectedCensus.EightOrder9
