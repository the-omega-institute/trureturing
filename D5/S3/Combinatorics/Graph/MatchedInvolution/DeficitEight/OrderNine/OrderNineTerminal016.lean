/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderNine/OrderNineTerminal016
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderNine/OrderNineTerminal016
   mirror-E: none(waiver:deficit-eight-mathematical-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.paper_deficit_eight; instance=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderNine/OrderNineTerminal016.terminal9_16_usable
   digest: The checked terminal filter selects precisely the usable connected representatives in the indicated batch. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.TerminalChecks

namespace AndresRezan.ConnectedCensus.EightOrder9

def rep16 : Labels 9 := [(0, 3), (1, 3), (2, 8), (4, 5), (4, 7), (5, 6), (6, 8), (7, 8)]

private theorem disconnected16 : ¬ (graphOf rep16).Connected :=
  disconnected_of_edge_cut rep16 [0, 1, 3] 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem usable16 : usableFast 8 rep16 = false :=
  unusable_of_disconnected rep16 disconnected16

def rep17 : Labels 9 := [(0, 3), (1, 3), (2, 4), (4, 5), (5, 8), (6, 7), (6, 8), (7, 8)]

private theorem disconnected17 : ¬ (graphOf rep17).Connected :=
  disconnected_of_edge_cut rep17 [0, 1, 3] 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem usable17 : usableFast 8 rep17 = false :=
  unusable_of_disconnected rep17 disconnected17

def rep18 : Labels 9 := [(0, 3), (1, 3), (2, 4), (4, 8), (5, 6), (5, 7), (6, 8), (7, 8)]

private theorem disconnected18 : ¬ (graphOf rep18).Connected :=
  disconnected_of_edge_cut rep18 [0, 1, 3] 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem usable18 : usableFast 8 rep18 = false :=
  unusable_of_disconnected rep18 disconnected18

def rep19 : Labels 9 := [(0, 4), (1, 7), (2, 7), (3, 8), (4, 5), (5, 6), (6, 8), (7, 8)]

private theorem usable19 : usableFast 8 rep19 = false :=
  unusable_of_nonlocal rep19 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)

def rep20 : Labels 9 := [(0, 4), (1, 5), (2, 7), (3, 7), (4, 6), (5, 8), (6, 8), (7, 8)]

private theorem usable20 : usableFast 8 rep20 = false :=
  unusable_of_nonlocal rep20 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)

def rep21 : Labels 9 := [(0, 4), (1, 4), (2, 8), (3, 7), (5, 6), (5, 8), (6, 7), (7, 8)]

private theorem disconnected21 : ¬ (graphOf rep21).Connected :=
  disconnected_of_edge_cut rep21 [0, 1, 4] 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem usable21 : usableFast 8 rep21 = false :=
  unusable_of_disconnected rep21 disconnected21

def rep22 : Labels 9 := [(0, 4), (1, 4), (2, 5), (3, 7), (5, 8), (6, 7), (6, 8), (7, 8)]

private theorem disconnected22 : ¬ (graphOf rep22).Connected :=
  disconnected_of_edge_cut rep22 [0, 1, 4] 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem usable22 : usableFast 8 rep22 = false :=
  unusable_of_disconnected rep22 disconnected22

def rep23 : Labels 9 := [(0, 3), (1, 8), (2, 8), (3, 8), (4, 6), (4, 7), (5, 6), (5, 7)]

private theorem disconnected23 : ¬ (graphOf rep23).Connected :=
  disconnected_of_edge_cut rep23 [0, 1, 2, 3, 8] 0 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem usable23 : usableFast 8 rep23 = false :=
  unusable_of_disconnected rep23 disconnected23

def rep24 : Labels 9 := [(0, 4), (1, 7), (2, 7), (3, 8), (4, 7), (5, 6), (5, 8), (6, 8)]

private theorem disconnected24 : ¬ (graphOf rep24).Connected :=
  disconnected_of_edge_cut rep24 [0, 1, 2, 4, 7] 0 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem usable24 : usableFast 8 rep24 = false :=
  unusable_of_disconnected rep24 disconnected24

def rep25 : Labels 9 := [(0, 4), (1, 5), (2, 8), (3, 8), (4, 6), (5, 8), (6, 7), (7, 8)]

private theorem usable25 : usableFast 8 rep25 = false :=
  unusable_of_nonlocal rep25 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)

def rep26 : Labels 9 := [(0, 4), (1, 7), (2, 7), (3, 8), (4, 8), (5, 6), (5, 7), (6, 8)]

private theorem usable26 : usableFast 8 rep26 = false :=
  unusable_of_nonlocal rep26 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)

def rep27 : Labels 9 := [(0, 5), (1, 4), (2, 8), (3, 8), (4, 5), (6, 7), (6, 8), (7, 8)]

private theorem disconnected27 : ¬ (graphOf rep27).Connected :=
  disconnected_of_edge_cut rep27 [0, 1, 4, 5] 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem usable27 : usableFast 8 rep27 = false :=
  unusable_of_disconnected rep27 disconnected27

def rep28 : Labels 9 := [(0, 5), (1, 4), (2, 8), (3, 7), (4, 8), (5, 7), (6, 7), (6, 8)]

private theorem isConnected28 : (graphOf rep28).Connected :=
  connected_of_spanning rep28 0 [(0, 5), (5, 7), (7, 3), (7, 6), (6, 8), (8, 2), (8, 4), (4, 1)] (by decide +kernel)
private theorem usable28 : usableFast 8 rep28 = true :=
  usable_of_connected rep28 isConnected28 (by decide +kernel)
    (localFast_of_witness rep28 [1, 0, 3, 2, 5, 4, 6, 8, 7] (by decide +kernel))

def rep29 : Labels 9 := [(0, 5), (1, 6), (2, 6), (3, 7), (4, 8), (5, 7), (6, 8), (7, 8)]

private theorem usable29 : usableFast 8 rep29 = false :=
  unusable_of_nonlocal rep29 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)

def rep30 : Labels 9 := [(0, 5), (1, 6), (2, 7), (3, 8), (4, 8), (5, 7), (6, 8), (7, 8)]

private theorem usable30 : usableFast 8 rep30 = false :=
  unusable_of_nonlocal rep30 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)

def rep31 : Labels 9 := [(0, 4), (1, 3), (2, 8), (3, 8), (4, 8), (5, 6), (5, 7), (6, 7)]

private theorem disconnected31 : ¬ (graphOf rep31).Connected :=
  disconnected_of_edge_cut rep31 [0, 1, 2, 3, 4, 8] 0 5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem usable31 : usableFast 8 rep31 = false :=
  unusable_of_disconnected rep31 disconnected31

def terminal9_16Input : List (Labels 9) := [rep16, rep17, rep18, rep19, rep20, rep21, rep22, rep23, rep24, rep25, rep26, rep27, rep28, rep29, rep30, rep31]
def terminal9_16Selected : List (Labels 9) := [rep28]
theorem terminal9_16_usable : terminal9_16Input.filter (usableFast 8) = terminal9_16Selected := by
  simp [terminal9_16Input, terminal9_16Selected, usable16, usable17, usable18, usable19, usable20, usable21, usable22, usable23, usable24, usable25, usable26, usable27, usable28, usable29, usable30, usable31]

end AndresRezan.ConnectedCensus.EightOrder9
