/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderNine/OrderNineTerminal272
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderNine/OrderNineTerminal272
   mirror-E: none(waiver:deficit-eight-mathematical-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.paper_deficit_eight; instance=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderNine/OrderNineTerminal272.terminal9_272_usable
   digest: The batch represents exactly the eligible graph isomorphism classes of its input. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.TerminalChecks

namespace AndresRezan.ConnectedCensus.EightOrder9

def rep272 : Labels 9 := [(2, 8), (3, 4), (3, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8)]

def rep273 : Labels 9 := [(2, 8), (3, 4), (3, 5), (4, 8), (5, 8), (6, 7), (6, 8), (7, 8)]

def rep274 : Labels 9 := [(2, 3), (3, 8), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8)]

def rep275 : Labels 9 := [(2, 6), (3, 8), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8)]

def rep276 : Labels 9 := [(2, 4), (3, 8), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]

def rep277 : Labels 9 := [(2, 6), (3, 8), (4, 6), (4, 8), (5, 7), (5, 8), (6, 7), (7, 8)]

def rep278 : Labels 9 := [(2, 8), (3, 7), (4, 5), (4, 8), (5, 7), (6, 7), (6, 8), (7, 8)]

def rep279 : Labels 9 := [(2, 7), (3, 4), (3, 8), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8)]

def rep280 : Labels 9 := [(2, 7), (3, 8), (4, 5), (4, 8), (5, 8), (6, 7), (6, 8), (7, 8)]

def rep281 : Labels 9 := [(2, 4), (3, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]

def rep282 : Labels 9 := [(2, 6), (3, 5), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]

def rep283 : Labels 9 := [(2, 6), (3, 8), (4, 7), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]

def rep284 : Labels 9 := [(2, 8), (3, 8), (4, 6), (4, 7), (5, 6), (5, 7), (6, 8), (7, 8)]

def rep285 : Labels 9 := [(2, 6), (3, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 8), (7, 8)]

def rep286 : Labels 9 := [(2, 5), (3, 5), (4, 6), (4, 7), (5, 8), (6, 7), (6, 8), (7, 8)]

def rep287 : Labels 9 := [(2, 8), (3, 8), (4, 5), (4, 7), (5, 6), (6, 7), (6, 8), (7, 8)]

def terminal9_272Input : List (Labels 9) := [rep272, rep273, rep274, rep275, rep276, rep277, rep278, rep279, rep280, rep281, rep282, rep283, rep284, rep285, rep286, rep287]
def terminal9_272Selected : List (Labels 9) := []
theorem terminal9_272_usable : TerminalCovers 8 terminal9_272Input terminal9_272Selected := by
  have checked : terminal9_272Input.filter (usableFast 8) = terminal9_272Selected := by
    have disconnected272 : ¬ (graphOf rep272).Connected :=
      disconnected_of_edge_cut rep272 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable272 : usableFast 8 rep272 = false :=
      unusable_of_disconnected rep272 disconnected272
    have disconnected273 : ¬ (graphOf rep273).Connected :=
      disconnected_of_edge_cut rep273 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable273 : usableFast 8 rep273 = false :=
      unusable_of_disconnected rep273 disconnected273
    have disconnected274 : ¬ (graphOf rep274).Connected :=
      disconnected_of_edge_cut rep274 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable274 : usableFast 8 rep274 = false :=
      unusable_of_disconnected rep274 disconnected274
    have disconnected275 : ¬ (graphOf rep275).Connected :=
      disconnected_of_edge_cut rep275 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable275 : usableFast 8 rep275 = false :=
      unusable_of_disconnected rep275 disconnected275
    have disconnected276 : ¬ (graphOf rep276).Connected :=
      disconnected_of_edge_cut rep276 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable276 : usableFast 8 rep276 = false :=
      unusable_of_disconnected rep276 disconnected276
    have disconnected277 : ¬ (graphOf rep277).Connected :=
      disconnected_of_edge_cut rep277 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable277 : usableFast 8 rep277 = false :=
      unusable_of_disconnected rep277 disconnected277
    have disconnected278 : ¬ (graphOf rep278).Connected :=
      disconnected_of_edge_cut rep278 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable278 : usableFast 8 rep278 = false :=
      unusable_of_disconnected rep278 disconnected278
    have disconnected279 : ¬ (graphOf rep279).Connected :=
      disconnected_of_edge_cut rep279 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable279 : usableFast 8 rep279 = false :=
      unusable_of_disconnected rep279 disconnected279
    have disconnected280 : ¬ (graphOf rep280).Connected :=
      disconnected_of_edge_cut rep280 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable280 : usableFast 8 rep280 = false :=
      unusable_of_disconnected rep280 disconnected280
    have disconnected281 : ¬ (graphOf rep281).Connected :=
      disconnected_of_edge_cut rep281 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable281 : usableFast 8 rep281 = false :=
      unusable_of_disconnected rep281 disconnected281
    have disconnected282 : ¬ (graphOf rep282).Connected :=
      disconnected_of_edge_cut rep282 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable282 : usableFast 8 rep282 = false :=
      unusable_of_disconnected rep282 disconnected282
    have disconnected283 : ¬ (graphOf rep283).Connected :=
      disconnected_of_edge_cut rep283 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable283 : usableFast 8 rep283 = false :=
      unusable_of_disconnected rep283 disconnected283
    have disconnected284 : ¬ (graphOf rep284).Connected :=
      disconnected_of_edge_cut rep284 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable284 : usableFast 8 rep284 = false :=
      unusable_of_disconnected rep284 disconnected284
    have disconnected285 : ¬ (graphOf rep285).Connected :=
      disconnected_of_edge_cut rep285 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable285 : usableFast 8 rep285 = false :=
      unusable_of_disconnected rep285 disconnected285
    have disconnected286 : ¬ (graphOf rep286).Connected :=
      disconnected_of_edge_cut rep286 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable286 : usableFast 8 rep286 = false :=
      unusable_of_disconnected rep286 disconnected286
    have disconnected287 : ¬ (graphOf rep287).Connected :=
      disconnected_of_edge_cut rep287 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable287 : usableFast 8 rep287 = false :=
      unusable_of_disconnected rep287 disconnected287
    simp [terminal9_272Input, terminal9_272Selected, usable272, usable273, usable274, usable275, usable276, usable277, usable278, usable279, usable280, usable281, usable282, usable283, usable284, usable285, usable286, usable287]
  rw [← checked]
  exact terminalCovers_filter terminal9_272Input

end AndresRezan.ConnectedCensus.EightOrder9
