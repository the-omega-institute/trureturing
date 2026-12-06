/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderNine/OrderNineTerminal304
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderNine/OrderNineTerminal304
   mirror-E: none(waiver:deficit-eight-mathematical-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.paper_deficit_eight; instance=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderNine/OrderNineTerminal304.terminal9_304_usable
   digest: The checked terminal filter selects precisely the usable connected representatives in the indicated batch. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.TerminalChecks

namespace AndresRezan.ConnectedCensus.EightOrder9

def rep304 : Labels 9 := [(3, 4), (3, 6), (4, 5), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]

private theorem disconnected304 : ¬ (graphOf rep304).Connected :=
  disconnected_of_edge_cut rep304 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem usable304 : usableFast 8 rep304 = false :=
  unusable_of_disconnected rep304 disconnected304

def rep305 : Labels 9 := [(3, 4), (3, 6), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]

private theorem disconnected305 : ¬ (graphOf rep305).Connected :=
  disconnected_of_edge_cut rep305 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem usable305 : usableFast 8 rep305 = false :=
  unusable_of_disconnected rep305 disconnected305

def rep306 : Labels 9 := [(3, 7), (3, 8), (4, 5), (4, 6), (5, 7), (5, 8), (6, 7), (6, 8)]

private theorem disconnected306 : ¬ (graphOf rep306).Connected :=
  disconnected_of_edge_cut rep306 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem usable306 : usableFast 8 rep306 = false :=
  unusable_of_disconnected rep306 disconnected306

def rep307 : Labels 9 := [(3, 6), (3, 8), (4, 6), (4, 8), (5, 7), (5, 8), (6, 7), (7, 8)]

private theorem disconnected307 : ¬ (graphOf rep307).Connected :=
  disconnected_of_edge_cut rep307 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem usable307 : usableFast 8 rep307 = false :=
  unusable_of_disconnected rep307 disconnected307

def rep308 : Labels 9 := [(3, 4), (3, 8), (4, 7), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]

private theorem disconnected308 : ¬ (graphOf rep308).Connected :=
  disconnected_of_edge_cut rep308 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem usable308 : usableFast 8 rep308 = false :=
  unusable_of_disconnected rep308 disconnected308

def rep309 : Labels 9 := [(3, 4), (4, 5), (4, 6), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]

private theorem disconnected309 : ¬ (graphOf rep309).Connected :=
  disconnected_of_edge_cut rep309 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem usable309 : usableFast 8 rep309 = false :=
  unusable_of_disconnected rep309 disconnected309

def rep310 : Labels 9 := [(3, 5), (4, 6), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]

private theorem disconnected310 : ¬ (graphOf rep310).Connected :=
  disconnected_of_edge_cut rep310 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem usable310 : usableFast 8 rep310 = false :=
  unusable_of_disconnected rep310 disconnected310

def rep311 : Labels 9 := [(3, 8), (4, 5), (4, 8), (5, 6), (5, 7), (6, 7), (6, 8), (7, 8)]

private theorem disconnected311 : ¬ (graphOf rep311).Connected :=
  disconnected_of_edge_cut rep311 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem usable311 : usableFast 8 rep311 = false :=
  unusable_of_disconnected rep311 disconnected311

def rep312 : Labels 9 := [(3, 7), (4, 6), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]

private theorem disconnected312 : ¬ (graphOf rep312).Connected :=
  disconnected_of_edge_cut rep312 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem usable312 : usableFast 8 rep312 = false :=
  unusable_of_disconnected rep312 disconnected312

def rep313 : Labels 9 := [(3, 8), (4, 7), (4, 8), (5, 6), (5, 8), (6, 7), (6, 8), (7, 8)]

private theorem disconnected313 : ¬ (graphOf rep313).Connected :=
  disconnected_of_edge_cut rep313 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem usable313 : usableFast 8 rep313 = false :=
  unusable_of_disconnected rep313 disconnected313

def rep314 : Labels 9 := [(3, 8), (4, 5), (4, 6), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]

private theorem disconnected314 : ¬ (graphOf rep314).Connected :=
  disconnected_of_edge_cut rep314 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem usable314 : usableFast 8 rep314 = false :=
  unusable_of_disconnected rep314 disconnected314

def rep315 : Labels 9 := [(3, 4), (3, 8), (4, 8), (5, 6), (5, 7), (6, 7), (6, 8), (7, 8)]

private theorem disconnected315 : ¬ (graphOf rep315).Connected :=
  disconnected_of_edge_cut rep315 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem usable315 : usableFast 8 rep315 = false :=
  unusable_of_disconnected rep315 disconnected315

def rep316 : Labels 9 := [(3, 4), (3, 8), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]

private theorem disconnected316 : ¬ (graphOf rep316).Connected :=
  disconnected_of_edge_cut rep316 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem usable316 : usableFast 8 rep316 = false :=
  unusable_of_disconnected rep316 disconnected316

def rep317 : Labels 9 := [(3, 4), (4, 8), (5, 6), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]

private theorem disconnected317 : ¬ (graphOf rep317).Connected :=
  disconnected_of_edge_cut rep317 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem usable317 : usableFast 8 rep317 = false :=
  unusable_of_disconnected rep317 disconnected317

def rep318 : Labels 9 := [(3, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]

private theorem disconnected318 : ¬ (graphOf rep318).Connected :=
  disconnected_of_edge_cut rep318 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem usable318 : usableFast 8 rep318 = false :=
  unusable_of_disconnected rep318 disconnected318

def rep319 : Labels 9 := [(3, 8), (4, 7), (5, 6), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]

private theorem disconnected319 : ¬ (graphOf rep319).Connected :=
  disconnected_of_edge_cut rep319 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem usable319 : usableFast 8 rep319 = false :=
  unusable_of_disconnected rep319 disconnected319

def terminal9_304Input : List (Labels 9) := [rep304, rep305, rep306, rep307, rep308, rep309, rep310, rep311, rep312, rep313, rep314, rep315, rep316, rep317, rep318, rep319]
def terminal9_304Selected : List (Labels 9) := []
theorem terminal9_304_usable : terminal9_304Input.filter (usableFast 8) = terminal9_304Selected := by
  simp [terminal9_304Input, terminal9_304Selected, usable304, usable305, usable306, usable307, usable308, usable309, usable310, usable311, usable312, usable313, usable314, usable315, usable316, usable317, usable318, usable319]

end AndresRezan.ConnectedCensus.EightOrder9
