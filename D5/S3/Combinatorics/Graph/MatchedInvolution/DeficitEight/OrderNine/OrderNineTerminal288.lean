/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderNine/OrderNineTerminal288
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderNine/OrderNineTerminal288
   mirror-E: none(waiver:deficit-eight-mathematical-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.paper_deficit_eight; instance=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderNine/OrderNineTerminal288.terminal9_288_usable
   digest: The batch represents exactly the eligible graph isomorphism classes of its input. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.TerminalChecks

namespace AndresRezan.ConnectedCensus.EightOrder9

def rep288 : Labels 9 := [(2, 4), (3, 4), (5, 6), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]

def rep289 : Labels 9 := [(2, 8), (3, 8), (4, 6), (4, 7), (5, 6), (5, 8), (6, 7), (7, 8)]

def rep290 : Labels 9 := [(2, 7), (3, 7), (4, 5), (4, 8), (5, 8), (6, 7), (6, 8), (7, 8)]

def rep291 : Labels 9 := [(2, 8), (3, 8), (4, 5), (4, 7), (5, 8), (6, 7), (6, 8), (7, 8)]

def rep292 : Labels 9 := [(2, 5), (3, 8), (4, 8), (5, 6), (5, 7), (6, 7), (6, 8), (7, 8)]

def rep293 : Labels 9 := [(2, 7), (3, 7), (4, 8), (5, 6), (5, 8), (6, 7), (6, 8), (7, 8)]

def rep294 : Labels 9 := [(2, 6), (3, 8), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]

def rep295 : Labels 9 := [(2, 3), (3, 8), (4, 7), (4, 8), (5, 6), (5, 8), (6, 8), (7, 8)]

def rep296 : Labels 9 := [(2, 3), (4, 5), (4, 6), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]

def rep297 : Labels 9 := [(2, 3), (4, 7), (4, 8), (5, 6), (5, 8), (6, 7), (6, 8), (7, 8)]

def rep298 : Labels 9 := [(2, 3), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]

def rep299 : Labels 9 := [(2, 3), (4, 8), (5, 6), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]

def rep300 : Labels 9 := [(2, 8), (3, 8), (4, 7), (4, 8), (5, 6), (5, 8), (6, 8), (7, 8)]

def rep301 : Labels 9 := [(3, 5), (3, 7), (4, 5), (4, 6), (5, 8), (6, 7), (6, 8), (7, 8)]

def rep302 : Labels 9 := [(3, 6), (3, 7), (4, 7), (4, 8), (5, 6), (5, 8), (6, 8), (7, 8)]

def rep303 : Labels 9 := [(3, 6), (3, 8), (4, 5), (4, 7), (5, 7), (5, 8), (6, 7), (6, 8)]

def terminal9_288Input : List (Labels 9) := [rep288, rep289, rep290, rep291, rep292, rep293, rep294, rep295, rep296, rep297, rep298, rep299, rep300, rep301, rep302, rep303]
def terminal9_288Selected : List (Labels 9) := []
theorem terminal9_288_usable : TerminalCovers 8 terminal9_288Input terminal9_288Selected := by
  have checked : terminal9_288Input.filter (usableFast 8) = terminal9_288Selected := by
    have disconnected288 : ¬ (graphOf rep288).Connected :=
      disconnected_of_edge_cut rep288 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable288 : usableFast 8 rep288 = false :=
      unusable_of_disconnected rep288 disconnected288
    have disconnected289 : ¬ (graphOf rep289).Connected :=
      disconnected_of_edge_cut rep289 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable289 : usableFast 8 rep289 = false :=
      unusable_of_disconnected rep289 disconnected289
    have disconnected290 : ¬ (graphOf rep290).Connected :=
      disconnected_of_edge_cut rep290 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable290 : usableFast 8 rep290 = false :=
      unusable_of_disconnected rep290 disconnected290
    have disconnected291 : ¬ (graphOf rep291).Connected :=
      disconnected_of_edge_cut rep291 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable291 : usableFast 8 rep291 = false :=
      unusable_of_disconnected rep291 disconnected291
    have disconnected292 : ¬ (graphOf rep292).Connected :=
      disconnected_of_edge_cut rep292 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable292 : usableFast 8 rep292 = false :=
      unusable_of_disconnected rep292 disconnected292
    have disconnected293 : ¬ (graphOf rep293).Connected :=
      disconnected_of_edge_cut rep293 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable293 : usableFast 8 rep293 = false :=
      unusable_of_disconnected rep293 disconnected293
    have disconnected294 : ¬ (graphOf rep294).Connected :=
      disconnected_of_edge_cut rep294 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable294 : usableFast 8 rep294 = false :=
      unusable_of_disconnected rep294 disconnected294
    have disconnected295 : ¬ (graphOf rep295).Connected :=
      disconnected_of_edge_cut rep295 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable295 : usableFast 8 rep295 = false :=
      unusable_of_disconnected rep295 disconnected295
    have disconnected296 : ¬ (graphOf rep296).Connected :=
      disconnected_of_edge_cut rep296 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable296 : usableFast 8 rep296 = false :=
      unusable_of_disconnected rep296 disconnected296
    have disconnected297 : ¬ (graphOf rep297).Connected :=
      disconnected_of_edge_cut rep297 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable297 : usableFast 8 rep297 = false :=
      unusable_of_disconnected rep297 disconnected297
    have disconnected298 : ¬ (graphOf rep298).Connected :=
      disconnected_of_edge_cut rep298 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable298 : usableFast 8 rep298 = false :=
      unusable_of_disconnected rep298 disconnected298
    have disconnected299 : ¬ (graphOf rep299).Connected :=
      disconnected_of_edge_cut rep299 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable299 : usableFast 8 rep299 = false :=
      unusable_of_disconnected rep299 disconnected299
    have disconnected300 : ¬ (graphOf rep300).Connected :=
      disconnected_of_edge_cut rep300 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable300 : usableFast 8 rep300 = false :=
      unusable_of_disconnected rep300 disconnected300
    have disconnected301 : ¬ (graphOf rep301).Connected :=
      disconnected_of_edge_cut rep301 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable301 : usableFast 8 rep301 = false :=
      unusable_of_disconnected rep301 disconnected301
    have disconnected302 : ¬ (graphOf rep302).Connected :=
      disconnected_of_edge_cut rep302 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable302 : usableFast 8 rep302 = false :=
      unusable_of_disconnected rep302 disconnected302
    have disconnected303 : ¬ (graphOf rep303).Connected :=
      disconnected_of_edge_cut rep303 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable303 : usableFast 8 rep303 = false :=
      unusable_of_disconnected rep303 disconnected303
    simp [terminal9_288Input, terminal9_288Selected, usable288, usable289, usable290, usable291, usable292, usable293, usable294, usable295, usable296, usable297, usable298, usable299, usable300, usable301, usable302, usable303]
  rw [← checked]
  exact terminalCovers_filter terminal9_288Input

end AndresRezan.ConnectedCensus.EightOrder9
