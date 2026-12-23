/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderNine/OrderNineTerminal240
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderNine/OrderNineTerminal240
   mirror-E: none(waiver:deficit-eight-mathematical-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.paper_deficit_eight; instance=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderNine/OrderNineTerminal240.terminal9_240_usable
   digest: The batch represents exactly the eligible graph isomorphism classes of its input. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.TerminalChecks

namespace AndresRezan.ConnectedCensus.EightOrder9

def rep240 : Labels 9 := [(2, 6), (3, 4), (3, 6), (4, 7), (5, 7), (5, 8), (6, 8), (7, 8)]

def rep241 : Labels 9 := [(2, 7), (3, 4), (3, 7), (4, 8), (5, 6), (5, 8), (6, 8), (7, 8)]

def rep242 : Labels 9 := [(2, 3), (3, 6), (4, 6), (4, 7), (5, 7), (5, 8), (6, 8), (7, 8)]

def rep243 : Labels 9 := [(2, 3), (3, 7), (4, 5), (4, 8), (5, 8), (6, 7), (6, 8), (7, 8)]

def rep244 : Labels 9 := [(2, 3), (3, 4), (4, 6), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]

def rep245 : Labels 9 := [(2, 6), (3, 5), (4, 7), (4, 8), (5, 6), (5, 8), (6, 7), (7, 8)]

def rep246 : Labels 9 := [(2, 7), (3, 6), (4, 5), (4, 8), (5, 8), (6, 7), (6, 8), (7, 8)]

def rep247 : Labels 9 := [(2, 4), (3, 8), (4, 8), (5, 6), (5, 7), (6, 7), (6, 8), (7, 8)]

def rep248 : Labels 9 := [(2, 3), (2, 4), (3, 8), (4, 7), (5, 6), (5, 8), (6, 7), (7, 8)]

def rep249 : Labels 9 := [(2, 5), (2, 8), (3, 4), (3, 8), (4, 7), (5, 7), (6, 7), (6, 8)]

def rep250 : Labels 9 := [(2, 3), (2, 4), (3, 8), (4, 7), (5, 7), (5, 8), (6, 7), (6, 8)]

def rep251 : Labels 9 := [(2, 8), (3, 6), (3, 7), (4, 5), (4, 7), (5, 8), (6, 8), (7, 8)]

def rep252 : Labels 9 := [(2, 6), (3, 6), (3, 8), (4, 6), (4, 7), (5, 7), (5, 8), (7, 8)]

def rep253 : Labels 9 := [(2, 6), (3, 4), (3, 7), (4, 8), (5, 6), (5, 7), (6, 8), (7, 8)]

def rep254 : Labels 9 := [(2, 8), (3, 4), (3, 5), (4, 7), (5, 8), (6, 7), (6, 8), (7, 8)]

def rep255 : Labels 9 := [(2, 6), (3, 4), (3, 5), (4, 8), (5, 7), (6, 7), (6, 8), (7, 8)]

def terminal9_240Input : List (Labels 9) := [rep240, rep241, rep242, rep243, rep244, rep245, rep246, rep247, rep248, rep249, rep250, rep251, rep252, rep253, rep254, rep255]
def terminal9_240Selected : List (Labels 9) := []
theorem terminal9_240_usable : TerminalCovers 8 terminal9_240Input terminal9_240Selected := by
  have checked : terminal9_240Input.filter (usableFast 8) = terminal9_240Selected := by
    have disconnected240 : ¬ (graphOf rep240).Connected :=
      disconnected_of_edge_cut rep240 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable240 : usableFast 8 rep240 = false :=
      unusable_of_disconnected rep240 disconnected240
    have disconnected241 : ¬ (graphOf rep241).Connected :=
      disconnected_of_edge_cut rep241 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable241 : usableFast 8 rep241 = false :=
      unusable_of_disconnected rep241 disconnected241
    have disconnected242 : ¬ (graphOf rep242).Connected :=
      disconnected_of_edge_cut rep242 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable242 : usableFast 8 rep242 = false :=
      unusable_of_disconnected rep242 disconnected242
    have disconnected243 : ¬ (graphOf rep243).Connected :=
      disconnected_of_edge_cut rep243 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable243 : usableFast 8 rep243 = false :=
      unusable_of_disconnected rep243 disconnected243
    have disconnected244 : ¬ (graphOf rep244).Connected :=
      disconnected_of_edge_cut rep244 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable244 : usableFast 8 rep244 = false :=
      unusable_of_disconnected rep244 disconnected244
    have disconnected245 : ¬ (graphOf rep245).Connected :=
      disconnected_of_edge_cut rep245 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable245 : usableFast 8 rep245 = false :=
      unusable_of_disconnected rep245 disconnected245
    have disconnected246 : ¬ (graphOf rep246).Connected :=
      disconnected_of_edge_cut rep246 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable246 : usableFast 8 rep246 = false :=
      unusable_of_disconnected rep246 disconnected246
    have disconnected247 : ¬ (graphOf rep247).Connected :=
      disconnected_of_edge_cut rep247 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable247 : usableFast 8 rep247 = false :=
      unusable_of_disconnected rep247 disconnected247
    have disconnected248 : ¬ (graphOf rep248).Connected :=
      disconnected_of_edge_cut rep248 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable248 : usableFast 8 rep248 = false :=
      unusable_of_disconnected rep248 disconnected248
    have disconnected249 : ¬ (graphOf rep249).Connected :=
      disconnected_of_edge_cut rep249 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable249 : usableFast 8 rep249 = false :=
      unusable_of_disconnected rep249 disconnected249
    have disconnected250 : ¬ (graphOf rep250).Connected :=
      disconnected_of_edge_cut rep250 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable250 : usableFast 8 rep250 = false :=
      unusable_of_disconnected rep250 disconnected250
    have disconnected251 : ¬ (graphOf rep251).Connected :=
      disconnected_of_edge_cut rep251 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable251 : usableFast 8 rep251 = false :=
      unusable_of_disconnected rep251 disconnected251
    have disconnected252 : ¬ (graphOf rep252).Connected :=
      disconnected_of_edge_cut rep252 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable252 : usableFast 8 rep252 = false :=
      unusable_of_disconnected rep252 disconnected252
    have disconnected253 : ¬ (graphOf rep253).Connected :=
      disconnected_of_edge_cut rep253 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable253 : usableFast 8 rep253 = false :=
      unusable_of_disconnected rep253 disconnected253
    have disconnected254 : ¬ (graphOf rep254).Connected :=
      disconnected_of_edge_cut rep254 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable254 : usableFast 8 rep254 = false :=
      unusable_of_disconnected rep254 disconnected254
    have disconnected255 : ¬ (graphOf rep255).Connected :=
      disconnected_of_edge_cut rep255 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable255 : usableFast 8 rep255 = false :=
      unusable_of_disconnected rep255 disconnected255
    simp [terminal9_240Input, terminal9_240Selected, usable240, usable241, usable242, usable243, usable244, usable245, usable246, usable247, usable248, usable249, usable250, usable251, usable252, usable253, usable254, usable255]
  rw [← checked]
  exact terminalCovers_filter terminal9_240Input

end AndresRezan.ConnectedCensus.EightOrder9
