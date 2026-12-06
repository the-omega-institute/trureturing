/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderNine/OrderNineTerminal048
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderNine/OrderNineTerminal048
   mirror-E: none(waiver:deficit-eight-mathematical-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.paper_deficit_eight; instance=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderNine/OrderNineTerminal048.terminal9_48_usable
   digest: The checked terminal filter selects precisely the usable connected representatives in the indicated batch. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.TerminalChecks

namespace AndresRezan.ConnectedCensus.EightOrder9

def rep48 : Labels 9 := [(0, 1), (2, 5), (3, 4), (4, 8), (5, 7), (6, 7), (6, 8), (7, 8)]

private theorem disconnected48 : ¬ (graphOf rep48).Connected :=
  disconnected_of_edge_cut rep48 [0, 1] 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem usable48 : usableFast 8 rep48 = false :=
  unusable_of_disconnected rep48 disconnected48

def rep49 : Labels 9 := [(0, 1), (2, 4), (3, 8), (4, 8), (5, 6), (5, 7), (6, 8), (7, 8)]

private theorem disconnected49 : ¬ (graphOf rep49).Connected :=
  disconnected_of_edge_cut rep49 [0, 1] 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem usable49 : usableFast 8 rep49 = false :=
  unusable_of_disconnected rep49 disconnected49

def rep50 : Labels 9 := [(0, 1), (2, 8), (3, 7), (4, 5), (4, 8), (5, 7), (6, 7), (6, 8)]

private theorem disconnected50 : ¬ (graphOf rep50).Connected :=
  disconnected_of_edge_cut rep50 [0, 1] 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem usable50 : usableFast 8 rep50 = false :=
  unusable_of_disconnected rep50 disconnected50

def rep51 : Labels 9 := [(0, 1), (2, 4), (3, 8), (4, 5), (5, 8), (6, 7), (6, 8), (7, 8)]

private theorem disconnected51 : ¬ (graphOf rep51).Connected :=
  disconnected_of_edge_cut rep51 [0, 1] 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem usable51 : usableFast 8 rep51 = false :=
  unusable_of_disconnected rep51 disconnected51

def rep52 : Labels 9 := [(0, 1), (2, 4), (3, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8)]

private theorem disconnected52 : ¬ (graphOf rep52).Connected :=
  disconnected_of_edge_cut rep52 [0, 1] 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem usable52 : usableFast 8 rep52 = false :=
  unusable_of_disconnected rep52 disconnected52

def rep53 : Labels 9 := [(0, 1), (2, 7), (3, 6), (4, 8), (5, 6), (5, 7), (6, 8), (7, 8)]

private theorem disconnected53 : ¬ (graphOf rep53).Connected :=
  disconnected_of_edge_cut rep53 [0, 1] 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem usable53 : usableFast 8 rep53 = false :=
  unusable_of_disconnected rep53 disconnected53

def rep54 : Labels 9 := [(0, 1), (2, 5), (3, 7), (4, 8), (5, 8), (6, 7), (6, 8), (7, 8)]

private theorem disconnected54 : ¬ (graphOf rep54).Connected :=
  disconnected_of_edge_cut rep54 [0, 1] 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem usable54 : usableFast 8 rep54 = false :=
  unusable_of_disconnected rep54 disconnected54

def rep55 : Labels 9 := [(0, 1), (2, 5), (3, 7), (4, 6), (5, 8), (6, 7), (6, 8), (7, 8)]

private theorem disconnected55 : ¬ (graphOf rep55).Connected :=
  disconnected_of_edge_cut rep55 [0, 1] 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem usable55 : usableFast 8 rep55 = false :=
  unusable_of_disconnected rep55 disconnected55

def rep56 : Labels 9 := [(0, 1), (2, 7), (3, 7), (4, 5), (4, 6), (5, 8), (6, 8), (7, 8)]

private theorem disconnected56 : ¬ (graphOf rep56).Connected :=
  disconnected_of_edge_cut rep56 [0, 1] 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem usable56 : usableFast 8 rep56 = false :=
  unusable_of_disconnected rep56 disconnected56

def rep57 : Labels 9 := [(0, 1), (2, 4), (3, 4), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]

private theorem disconnected57 : ¬ (graphOf rep57).Connected :=
  disconnected_of_edge_cut rep57 [0, 1] 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem usable57 : usableFast 8 rep57 = false :=
  unusable_of_disconnected rep57 disconnected57

def rep58 : Labels 9 := [(0, 1), (2, 7), (3, 7), (4, 5), (4, 8), (5, 8), (6, 7), (6, 8)]

private theorem disconnected58 : ¬ (graphOf rep58).Connected :=
  disconnected_of_edge_cut rep58 [0, 1] 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem usable58 : usableFast 8 rep58 = false :=
  unusable_of_disconnected rep58 disconnected58

def rep59 : Labels 9 := [(0, 1), (2, 8), (3, 8), (4, 5), (4, 7), (5, 6), (6, 8), (7, 8)]

private theorem disconnected59 : ¬ (graphOf rep59).Connected :=
  disconnected_of_edge_cut rep59 [0, 1] 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem usable59 : usableFast 8 rep59 = false :=
  unusable_of_disconnected rep59 disconnected59

def rep60 : Labels 9 := [(0, 1), (2, 6), (3, 6), (4, 7), (5, 7), (5, 8), (6, 8), (7, 8)]

private theorem disconnected60 : ¬ (graphOf rep60).Connected :=
  disconnected_of_edge_cut rep60 [0, 1] 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem usable60 : usableFast 8 rep60 = false :=
  unusable_of_disconnected rep60 disconnected60

def rep61 : Labels 9 := [(0, 1), (2, 7), (3, 8), (4, 8), (5, 6), (5, 7), (6, 8), (7, 8)]

private theorem disconnected61 : ¬ (graphOf rep61).Connected :=
  disconnected_of_edge_cut rep61 [0, 1] 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem usable61 : usableFast 8 rep61 = false :=
  unusable_of_disconnected rep61 disconnected61

def rep62 : Labels 9 := [(0, 1), (2, 5), (3, 8), (4, 8), (5, 7), (6, 7), (6, 8), (7, 8)]

private theorem disconnected62 : ¬ (graphOf rep62).Connected :=
  disconnected_of_edge_cut rep62 [0, 1] 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem usable62 : usableFast 8 rep62 = false :=
  unusable_of_disconnected rep62 disconnected62

def rep63 : Labels 9 := [(0, 1), (2, 7), (3, 7), (4, 8), (5, 6), (5, 8), (6, 8), (7, 8)]

private theorem disconnected63 : ¬ (graphOf rep63).Connected :=
  disconnected_of_edge_cut rep63 [0, 1] 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem usable63 : usableFast 8 rep63 = false :=
  unusable_of_disconnected rep63 disconnected63

def terminal9_48Input : List (Labels 9) := [rep48, rep49, rep50, rep51, rep52, rep53, rep54, rep55, rep56, rep57, rep58, rep59, rep60, rep61, rep62, rep63]
def terminal9_48Selected : List (Labels 9) := []
theorem terminal9_48_usable : terminal9_48Input.filter (usableFast 8) = terminal9_48Selected := by
  simp [terminal9_48Input, terminal9_48Selected, usable48, usable49, usable50, usable51, usable52, usable53, usable54, usable55, usable56, usable57, usable58, usable59, usable60, usable61, usable62, usable63]

end AndresRezan.ConnectedCensus.EightOrder9
