/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderNine/OrderNineTerminal256
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderNine/OrderNineTerminal256
   mirror-E: none(waiver:deficit-eight-mathematical-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.paper_deficit_eight; instance=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderNine/OrderNineTerminal256.terminal9_256_usable
   digest: The batch represents exactly the eligible graph isomorphism classes of its input. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.TerminalChecks

namespace AndresRezan.ConnectedCensus.EightOrder9

def rep256 : Labels 9 := [(2, 6), (3, 4), (3, 8), (4, 7), (5, 7), (5, 8), (6, 7), (6, 8)]

def rep257 : Labels 9 := [(2, 3), (3, 8), (4, 5), (4, 7), (5, 8), (6, 7), (6, 8), (7, 8)]

def rep258 : Labels 9 := [(2, 3), (3, 6), (4, 5), (4, 8), (5, 7), (6, 7), (6, 8), (7, 8)]

def rep259 : Labels 9 := [(2, 6), (2, 7), (3, 4), (3, 5), (4, 8), (5, 8), (6, 8), (7, 8)]

def rep260 : Labels 9 := [(2, 6), (3, 6), (3, 7), (4, 7), (4, 8), (5, 7), (5, 8), (6, 8)]

def rep261 : Labels 9 := [(2, 7), (3, 4), (3, 5), (4, 8), (5, 8), (6, 7), (6, 8), (7, 8)]

def rep262 : Labels 9 := [(2, 3), (3, 8), (4, 6), (4, 7), (5, 6), (5, 7), (6, 8), (7, 8)]

def rep263 : Labels 9 := [(2, 3), (3, 4), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]

def rep264 : Labels 9 := [(2, 6), (3, 8), (4, 6), (4, 7), (5, 7), (5, 8), (6, 8), (7, 8)]

def rep265 : Labels 9 := [(2, 6), (3, 8), (4, 5), (4, 7), (5, 8), (6, 7), (6, 8), (7, 8)]

def rep266 : Labels 9 := [(2, 6), (3, 5), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8)]

def rep267 : Labels 9 := [(2, 5), (3, 6), (4, 5), (4, 7), (5, 8), (6, 7), (6, 8), (7, 8)]

def rep268 : Labels 9 := [(2, 4), (3, 6), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]

def rep269 : Labels 9 := [(2, 4), (3, 8), (4, 6), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]

def rep270 : Labels 9 := [(2, 7), (3, 6), (4, 7), (4, 8), (5, 6), (5, 8), (6, 8), (7, 8)]

def rep271 : Labels 9 := [(2, 4), (3, 5), (4, 6), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]

def terminal9_256Input : List (Labels 9) := [rep256, rep257, rep258, rep259, rep260, rep261, rep262, rep263, rep264, rep265, rep266, rep267, rep268, rep269, rep270, rep271]
def terminal9_256Selected : List (Labels 9) := []
theorem terminal9_256_usable : TerminalCovers 8 terminal9_256Input terminal9_256Selected := by
  have checked : terminal9_256Input.filter (usableFast 8) = terminal9_256Selected := by
    have disconnected256 : ¬ (graphOf rep256).Connected :=
      disconnected_of_edge_cut rep256 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable256 : usableFast 8 rep256 = false :=
      unusable_of_disconnected rep256 disconnected256
    have disconnected257 : ¬ (graphOf rep257).Connected :=
      disconnected_of_edge_cut rep257 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable257 : usableFast 8 rep257 = false :=
      unusable_of_disconnected rep257 disconnected257
    have disconnected258 : ¬ (graphOf rep258).Connected :=
      disconnected_of_edge_cut rep258 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable258 : usableFast 8 rep258 = false :=
      unusable_of_disconnected rep258 disconnected258
    have disconnected259 : ¬ (graphOf rep259).Connected :=
      disconnected_of_edge_cut rep259 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable259 : usableFast 8 rep259 = false :=
      unusable_of_disconnected rep259 disconnected259
    have disconnected260 : ¬ (graphOf rep260).Connected :=
      disconnected_of_edge_cut rep260 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable260 : usableFast 8 rep260 = false :=
      unusable_of_disconnected rep260 disconnected260
    have disconnected261 : ¬ (graphOf rep261).Connected :=
      disconnected_of_edge_cut rep261 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable261 : usableFast 8 rep261 = false :=
      unusable_of_disconnected rep261 disconnected261
    have disconnected262 : ¬ (graphOf rep262).Connected :=
      disconnected_of_edge_cut rep262 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable262 : usableFast 8 rep262 = false :=
      unusable_of_disconnected rep262 disconnected262
    have disconnected263 : ¬ (graphOf rep263).Connected :=
      disconnected_of_edge_cut rep263 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable263 : usableFast 8 rep263 = false :=
      unusable_of_disconnected rep263 disconnected263
    have disconnected264 : ¬ (graphOf rep264).Connected :=
      disconnected_of_edge_cut rep264 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable264 : usableFast 8 rep264 = false :=
      unusable_of_disconnected rep264 disconnected264
    have disconnected265 : ¬ (graphOf rep265).Connected :=
      disconnected_of_edge_cut rep265 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable265 : usableFast 8 rep265 = false :=
      unusable_of_disconnected rep265 disconnected265
    have disconnected266 : ¬ (graphOf rep266).Connected :=
      disconnected_of_edge_cut rep266 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable266 : usableFast 8 rep266 = false :=
      unusable_of_disconnected rep266 disconnected266
    have disconnected267 : ¬ (graphOf rep267).Connected :=
      disconnected_of_edge_cut rep267 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable267 : usableFast 8 rep267 = false :=
      unusable_of_disconnected rep267 disconnected267
    have disconnected268 : ¬ (graphOf rep268).Connected :=
      disconnected_of_edge_cut rep268 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable268 : usableFast 8 rep268 = false :=
      unusable_of_disconnected rep268 disconnected268
    have disconnected269 : ¬ (graphOf rep269).Connected :=
      disconnected_of_edge_cut rep269 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable269 : usableFast 8 rep269 = false :=
      unusable_of_disconnected rep269 disconnected269
    have disconnected270 : ¬ (graphOf rep270).Connected :=
      disconnected_of_edge_cut rep270 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable270 : usableFast 8 rep270 = false :=
      unusable_of_disconnected rep270 disconnected270
    have disconnected271 : ¬ (graphOf rep271).Connected :=
      disconnected_of_edge_cut rep271 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable271 : usableFast 8 rep271 = false :=
      unusable_of_disconnected rep271 disconnected271
    simp [terminal9_256Input, terminal9_256Selected, usable256, usable257, usable258, usable259, usable260, usable261, usable262, usable263, usable264, usable265, usable266, usable267, usable268, usable269, usable270, usable271]
  rw [← checked]
  exact terminalCovers_filter terminal9_256Input

end AndresRezan.ConnectedCensus.EightOrder9
