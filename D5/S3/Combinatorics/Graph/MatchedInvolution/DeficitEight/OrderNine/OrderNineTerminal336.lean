/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderNine/OrderNineTerminal336
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderNine/OrderNineTerminal336
   mirror-E: none(waiver:deficit-eight-mathematical-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.paper_deficit_eight; instance=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderNine/OrderNineTerminal336.terminal9_336_usable
   digest: The checked terminal filter selects precisely the usable connected representatives in the indicated batch. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.TerminalChecks

namespace AndresRezan.ConnectedCensus.EightOrder9

def rep336 : Labels 9 := [(2, 7), (3, 8), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]

private theorem disconnected336 : ¬ (graphOf rep336).Connected :=
  disconnected_of_edge_cut rep336 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem usable336 : usableFast 8 rep336 = false :=
  unusable_of_disconnected rep336 disconnected336

def rep337 : Labels 9 := [(3, 8), (4, 8), (5, 6), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]

private theorem disconnected337 : ¬ (graphOf rep337).Connected :=
  disconnected_of_edge_cut rep337 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem usable337 : usableFast 8 rep337 = false :=
  unusable_of_disconnected rep337 disconnected337

def rep338 : Labels 9 := [(3, 7), (3, 8), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8)]

private theorem disconnected338 : ¬ (graphOf rep338).Connected :=
  disconnected_of_edge_cut rep338 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem usable338 : usableFast 8 rep338 = false :=
  unusable_of_disconnected rep338 disconnected338

def rep339 : Labels 9 := [(3, 8), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]

private theorem disconnected339 : ¬ (graphOf rep339).Connected :=
  disconnected_of_edge_cut rep339 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem usable339 : usableFast 8 rep339 = false :=
  unusable_of_disconnected rep339 disconnected339

def rep340 : Labels 9 := [(0, 7), (1, 8), (2, 8), (3, 8), (4, 8), (5, 8), (6, 8), (7, 8)]

private theorem usable340 : usableFast 8 rep340 = false :=
  unusable_of_nonlocal rep340 (localFast_false_of_search (by decide +kernel)) (by decide +kernel)

def rep341 : Labels 9 := [(1, 8), (2, 8), (3, 8), (4, 8), (5, 8), (6, 7), (6, 8), (7, 8)]

private theorem disconnected341 : ¬ (graphOf rep341).Connected :=
  disconnected_of_edge_cut rep341 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem usable341 : usableFast 8 rep341 = false :=
  unusable_of_disconnected rep341 disconnected341

def rep342 : Labels 9 := [(4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8), (6, 8), (7, 8)]

private theorem disconnected342 : ¬ (graphOf rep342).Connected :=
  disconnected_of_edge_cut rep342 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem usable342 : usableFast 8 rep342 = false :=
  unusable_of_disconnected rep342 disconnected342

def rep343 : Labels 9 := [(4, 7), (4, 8), (5, 6), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]

private theorem disconnected343 : ¬ (graphOf rep343).Connected :=
  disconnected_of_edge_cut rep343 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem usable343 : usableFast 8 rep343 = false :=
  unusable_of_disconnected rep343 disconnected343

def rep344 : Labels 9 := [(0, 8), (1, 8), (2, 8), (3, 8), (4, 8), (5, 8), (6, 8), (7, 8)]

private theorem isConnected344 : (graphOf rep344).Connected :=
  connected_of_spanning rep344 0 [(0, 8), (8, 1), (8, 2), (8, 3), (8, 4), (8, 5), (8, 6), (8, 7)] (by decide +kernel)
private theorem usable344 : usableFast 8 rep344 = true :=
  usable_of_connected rep344 isConnected344 (by decide +kernel)
    (localFast_of_witness rep344 [1, 0, 3, 2, 5, 4, 7, 6, 8] (by decide +kernel))

def terminal9_336Input : List (Labels 9) := [rep336, rep337, rep338, rep339, rep340, rep341, rep342, rep343, rep344]
def terminal9_336Selected : List (Labels 9) := [rep344]
theorem terminal9_336_usable : terminal9_336Input.filter (usableFast 8) = terminal9_336Selected := by
  simp [terminal9_336Input, terminal9_336Selected, usable336, usable337, usable338, usable339, usable340, usable341, usable342, usable343, usable344]

end AndresRezan.ConnectedCensus.EightOrder9
