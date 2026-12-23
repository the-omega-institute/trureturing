/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderNine/OrderNineTerminal224
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderNine/OrderNineTerminal224
   mirror-E: none(waiver:deficit-eight-mathematical-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.paper_deficit_eight; instance=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderNine/OrderNineTerminal224.terminal9_224_usable
   digest: The batch represents exactly the eligible graph isomorphism classes of its input. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.TerminalChecks

namespace AndresRezan.ConnectedCensus.EightOrder9

def rep224 : Labels 9 := [(1, 8), (2, 8), (3, 8), (4, 5), (4, 6), (5, 7), (6, 7), (7, 8)]

def rep225 : Labels 9 := [(1, 8), (2, 8), (3, 8), (4, 5), (4, 7), (5, 7), (6, 7), (6, 8)]

def rep226 : Labels 9 := [(1, 6), (2, 8), (3, 8), (4, 8), (5, 6), (5, 7), (6, 7), (7, 8)]

def rep227 : Labels 9 := [(1, 7), (2, 7), (3, 7), (4, 8), (5, 6), (5, 8), (6, 8), (7, 8)]

def rep228 : Labels 9 := [(1, 8), (2, 8), (3, 8), (4, 5), (4, 7), (5, 6), (6, 8), (7, 8)]

def rep229 : Labels 9 := [(1, 7), (2, 8), (3, 8), (4, 8), (5, 6), (5, 7), (6, 8), (7, 8)]

def rep230 : Labels 9 := [(1, 5), (2, 8), (3, 8), (4, 8), (5, 7), (6, 7), (6, 8), (7, 8)]

def rep231 : Labels 9 := [(1, 7), (2, 6), (3, 8), (4, 8), (5, 8), (6, 7), (6, 8), (7, 8)]

def rep232 : Labels 9 := [(1, 5), (2, 8), (3, 8), (4, 8), (5, 8), (6, 7), (6, 8), (7, 8)]

def rep233 : Labels 9 := [(2, 3), (2, 4), (3, 4), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]

def rep234 : Labels 9 := [(2, 3), (2, 4), (3, 7), (4, 7), (5, 6), (5, 8), (6, 8), (7, 8)]

def rep235 : Labels 9 := [(2, 3), (2, 8), (3, 8), (4, 5), (4, 7), (5, 7), (6, 7), (6, 8)]

def rep236 : Labels 9 := [(2, 6), (3, 4), (3, 7), (4, 7), (5, 6), (5, 8), (6, 8), (7, 8)]

def rep237 : Labels 9 := [(2, 8), (3, 4), (3, 7), (4, 7), (5, 6), (5, 8), (6, 8), (7, 8)]

def rep238 : Labels 9 := [(2, 3), (2, 5), (3, 4), (4, 8), (5, 7), (6, 7), (6, 8), (7, 8)]

def rep239 : Labels 9 := [(2, 3), (2, 5), (3, 4), (4, 8), (5, 8), (6, 7), (6, 8), (7, 8)]

def terminal9_224Input : List (Labels 9) := [rep224, rep225, rep226, rep227, rep228, rep229, rep230, rep231, rep232, rep233, rep234, rep235, rep236, rep237, rep238, rep239]
def terminal9_224Selected : List (Labels 9) := []
theorem terminal9_224_usable : TerminalCovers 8 terminal9_224Input terminal9_224Selected := by
  have checked : terminal9_224Input.filter (usableFast 8) = terminal9_224Selected := by
    have disconnected224 : ¬ (graphOf rep224).Connected :=
      disconnected_of_edge_cut rep224 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable224 : usableFast 8 rep224 = false :=
      unusable_of_disconnected rep224 disconnected224
    have disconnected225 : ¬ (graphOf rep225).Connected :=
      disconnected_of_edge_cut rep225 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable225 : usableFast 8 rep225 = false :=
      unusable_of_disconnected rep225 disconnected225
    have disconnected226 : ¬ (graphOf rep226).Connected :=
      disconnected_of_edge_cut rep226 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable226 : usableFast 8 rep226 = false :=
      unusable_of_disconnected rep226 disconnected226
    have disconnected227 : ¬ (graphOf rep227).Connected :=
      disconnected_of_edge_cut rep227 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable227 : usableFast 8 rep227 = false :=
      unusable_of_disconnected rep227 disconnected227
    have disconnected228 : ¬ (graphOf rep228).Connected :=
      disconnected_of_edge_cut rep228 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable228 : usableFast 8 rep228 = false :=
      unusable_of_disconnected rep228 disconnected228
    have disconnected229 : ¬ (graphOf rep229).Connected :=
      disconnected_of_edge_cut rep229 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable229 : usableFast 8 rep229 = false :=
      unusable_of_disconnected rep229 disconnected229
    have disconnected230 : ¬ (graphOf rep230).Connected :=
      disconnected_of_edge_cut rep230 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable230 : usableFast 8 rep230 = false :=
      unusable_of_disconnected rep230 disconnected230
    have disconnected231 : ¬ (graphOf rep231).Connected :=
      disconnected_of_edge_cut rep231 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable231 : usableFast 8 rep231 = false :=
      unusable_of_disconnected rep231 disconnected231
    have disconnected232 : ¬ (graphOf rep232).Connected :=
      disconnected_of_edge_cut rep232 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable232 : usableFast 8 rep232 = false :=
      unusable_of_disconnected rep232 disconnected232
    have disconnected233 : ¬ (graphOf rep233).Connected :=
      disconnected_of_edge_cut rep233 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable233 : usableFast 8 rep233 = false :=
      unusable_of_disconnected rep233 disconnected233
    have disconnected234 : ¬ (graphOf rep234).Connected :=
      disconnected_of_edge_cut rep234 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable234 : usableFast 8 rep234 = false :=
      unusable_of_disconnected rep234 disconnected234
    have disconnected235 : ¬ (graphOf rep235).Connected :=
      disconnected_of_edge_cut rep235 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable235 : usableFast 8 rep235 = false :=
      unusable_of_disconnected rep235 disconnected235
    have disconnected236 : ¬ (graphOf rep236).Connected :=
      disconnected_of_edge_cut rep236 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable236 : usableFast 8 rep236 = false :=
      unusable_of_disconnected rep236 disconnected236
    have disconnected237 : ¬ (graphOf rep237).Connected :=
      disconnected_of_edge_cut rep237 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable237 : usableFast 8 rep237 = false :=
      unusable_of_disconnected rep237 disconnected237
    have disconnected238 : ¬ (graphOf rep238).Connected :=
      disconnected_of_edge_cut rep238 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable238 : usableFast 8 rep238 = false :=
      unusable_of_disconnected rep238 disconnected238
    have disconnected239 : ¬ (graphOf rep239).Connected :=
      disconnected_of_edge_cut rep239 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable239 : usableFast 8 rep239 = false :=
      unusable_of_disconnected rep239 disconnected239
    simp [terminal9_224Input, terminal9_224Selected, usable224, usable225, usable226, usable227, usable228, usable229, usable230, usable231, usable232, usable233, usable234, usable235, usable236, usable237, usable238, usable239]
  rw [← checked]
  exact terminalCovers_filter terminal9_224Input

end AndresRezan.ConnectedCensus.EightOrder9
