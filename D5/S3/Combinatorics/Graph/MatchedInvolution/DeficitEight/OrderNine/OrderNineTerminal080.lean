/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderNine/OrderNineTerminal080
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderNine/OrderNineTerminal080
   mirror-E: none(waiver:deficit-eight-mathematical-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.paper_deficit_eight; instance=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderNine/OrderNineTerminal080.terminal9_80_usable
   digest: The checked terminal filter selects precisely the usable connected representatives in the indicated batch. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.TerminalChecks

namespace AndresRezan.ConnectedCensus.EightOrder9

def rep80 : Labels 9 := [(1, 8), (2, 7), (3, 4), (3, 6), (4, 5), (5, 8), (6, 7), (7, 8)]

private theorem disconnected80 : ¬ (graphOf rep80).Connected :=
  disconnected_of_edge_cut rep80 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem usable80 : usableFast 8 rep80 = false :=
  unusable_of_disconnected rep80 disconnected80

def rep81 : Labels 9 := [(1, 3), (2, 7), (3, 8), (4, 5), (4, 6), (5, 7), (6, 8), (7, 8)]

private theorem disconnected81 : ¬ (graphOf rep81).Connected :=
  disconnected_of_edge_cut rep81 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem usable81 : usableFast 8 rep81 = false :=
  unusable_of_disconnected rep81 disconnected81

def rep82 : Labels 9 := [(1, 3), (2, 7), (3, 4), (4, 5), (5, 8), (6, 7), (6, 8), (7, 8)]

private theorem disconnected82 : ¬ (graphOf rep82).Connected :=
  disconnected_of_edge_cut rep82 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem usable82 : usableFast 8 rep82 = false :=
  unusable_of_disconnected rep82 disconnected82

def rep83 : Labels 9 := [(1, 3), (2, 7), (3, 4), (4, 8), (5, 6), (5, 7), (6, 8), (7, 8)]

private theorem disconnected83 : ¬ (graphOf rep83).Connected :=
  disconnected_of_edge_cut rep83 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem usable83 : usableFast 8 rep83 = false :=
  unusable_of_disconnected rep83 disconnected83

def rep84 : Labels 9 := [(1, 4), (2, 3), (3, 8), (4, 7), (5, 6), (5, 8), (6, 7), (7, 8)]

private theorem disconnected84 : ¬ (graphOf rep84).Connected :=
  disconnected_of_edge_cut rep84 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem usable84 : usableFast 8 rep84 = false :=
  unusable_of_disconnected rep84 disconnected84

def rep85 : Labels 9 := [(1, 3), (2, 4), (3, 5), (4, 7), (5, 8), (6, 7), (6, 8), (7, 8)]

private theorem disconnected85 : ¬ (graphOf rep85).Connected :=
  disconnected_of_edge_cut rep85 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem usable85 : usableFast 8 rep85 = false :=
  unusable_of_disconnected rep85 disconnected85

def rep86 : Labels 9 := [(1, 7), (1, 8), (2, 7), (2, 8), (3, 5), (3, 6), (4, 5), (4, 6)]

private theorem disconnected86 : ¬ (graphOf rep86).Connected :=
  disconnected_of_edge_cut rep86 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem usable86 : usableFast 8 rep86 = false :=
  unusable_of_disconnected rep86 disconnected86

def rep87 : Labels 9 := [(1, 8), (2, 4), (2, 5), (3, 4), (3, 5), (6, 7), (6, 8), (7, 8)]

private theorem disconnected87 : ¬ (graphOf rep87).Connected :=
  disconnected_of_edge_cut rep87 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem usable87 : usableFast 8 rep87 = false :=
  unusable_of_disconnected rep87 disconnected87

def rep88 : Labels 9 := [(1, 3), (2, 7), (3, 7), (4, 5), (4, 6), (5, 8), (6, 8), (7, 8)]

private theorem disconnected88 : ¬ (graphOf rep88).Connected :=
  disconnected_of_edge_cut rep88 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem usable88 : usableFast 8 rep88 = false :=
  unusable_of_disconnected rep88 disconnected88

def rep89 : Labels 9 := [(1, 4), (2, 3), (3, 4), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]

private theorem disconnected89 : ¬ (graphOf rep89).Connected :=
  disconnected_of_edge_cut rep89 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem usable89 : usableFast 8 rep89 = false :=
  unusable_of_disconnected rep89 disconnected89

def rep90 : Labels 9 := [(1, 8), (2, 7), (3, 4), (3, 8), (4, 8), (5, 6), (5, 7), (6, 7)]

private theorem disconnected90 : ¬ (graphOf rep90).Connected :=
  disconnected_of_edge_cut rep90 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem usable90 : usableFast 8 rep90 = false :=
  unusable_of_disconnected rep90 disconnected90

def rep91 : Labels 9 := [(1, 3), (2, 8), (3, 4), (4, 5), (5, 8), (6, 7), (6, 8), (7, 8)]

private theorem disconnected91 : ¬ (graphOf rep91).Connected :=
  disconnected_of_edge_cut rep91 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem usable91 : usableFast 8 rep91 = false :=
  unusable_of_disconnected rep91 disconnected91

def rep92 : Labels 9 := [(1, 3), (2, 7), (3, 7), (4, 5), (4, 8), (5, 8), (6, 7), (6, 8)]

private theorem disconnected92 : ¬ (graphOf rep92).Connected :=
  disconnected_of_edge_cut rep92 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem usable92 : usableFast 8 rep92 = false :=
  unusable_of_disconnected rep92 disconnected92

def rep93 : Labels 9 := [(1, 4), (2, 6), (3, 7), (4, 6), (5, 7), (5, 8), (6, 8), (7, 8)]

private theorem disconnected93 : ¬ (graphOf rep93).Connected :=
  disconnected_of_edge_cut rep93 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem usable93 : usableFast 8 rep93 = false :=
  unusable_of_disconnected rep93 disconnected93

def rep94 : Labels 9 := [(1, 4), (2, 7), (3, 8), (4, 7), (5, 6), (5, 8), (6, 8), (7, 8)]

private theorem disconnected94 : ¬ (graphOf rep94).Connected :=
  disconnected_of_edge_cut rep94 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem usable94 : usableFast 8 rep94 = false :=
  unusable_of_disconnected rep94 disconnected94

def rep95 : Labels 9 := [(1, 3), (2, 8), (3, 8), (4, 5), (4, 7), (5, 6), (6, 8), (7, 8)]

private theorem disconnected95 : ¬ (graphOf rep95).Connected :=
  disconnected_of_edge_cut rep95 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem usable95 : usableFast 8 rep95 = false :=
  unusable_of_disconnected rep95 disconnected95

def terminal9_80Input : List (Labels 9) := [rep80, rep81, rep82, rep83, rep84, rep85, rep86, rep87, rep88, rep89, rep90, rep91, rep92, rep93, rep94, rep95]
def terminal9_80Selected : List (Labels 9) := []
theorem terminal9_80_usable : terminal9_80Input.filter (usableFast 8) = terminal9_80Selected := by
  simp [terminal9_80Input, terminal9_80Selected, usable80, usable81, usable82, usable83, usable84, usable85, usable86, usable87, usable88, usable89, usable90, usable91, usable92, usable93, usable94, usable95]

end AndresRezan.ConnectedCensus.EightOrder9
