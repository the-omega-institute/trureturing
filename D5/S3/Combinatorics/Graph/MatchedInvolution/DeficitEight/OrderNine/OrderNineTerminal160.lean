/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderNine/OrderNineTerminal160
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderNine/OrderNineTerminal160
   mirror-E: none(waiver:deficit-eight-mathematical-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.paper_deficit_eight; instance=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderNine/OrderNineTerminal160.terminal9_160_usable
   digest: The batch represents exactly the eligible graph isomorphism classes of its input. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.TerminalChecks

namespace AndresRezan.ConnectedCensus.EightOrder9

def rep160 : Labels 9 := [(0, 1), (2, 8), (3, 8), (4, 8), (5, 6), (5, 7), (6, 8), (7, 8)]

def rep161 : Labels 9 := [(0, 1), (2, 7), (3, 8), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8)]

def rep162 : Labels 9 := [(0, 1), (2, 7), (3, 8), (4, 8), (5, 8), (6, 7), (6, 8), (7, 8)]

def rep163 : Labels 9 := [(0, 1), (2, 8), (3, 8), (4, 7), (5, 7), (6, 7), (6, 8), (7, 8)]

def rep164 : Labels 9 := [(1, 7), (1, 8), (2, 3), (2, 8), (3, 7), (4, 5), (4, 6), (5, 6)]

def rep165 : Labels 9 := [(1, 8), (2, 3), (2, 4), (3, 4), (5, 6), (5, 7), (6, 8), (7, 8)]

def rep166 : Labels 9 := [(1, 2), (2, 8), (3, 4), (3, 5), (4, 5), (6, 7), (6, 8), (7, 8)]

def rep167 : Labels 9 := [(1, 8), (2, 7), (3, 4), (3, 5), (4, 5), (6, 7), (6, 8), (7, 8)]

def rep168 : Labels 9 := [(1, 3), (2, 7), (3, 4), (4, 7), (5, 6), (5, 8), (6, 8), (7, 8)]

def rep169 : Labels 9 := [(1, 8), (2, 7), (3, 4), (3, 5), (4, 8), (5, 7), (6, 7), (6, 8)]

def rep170 : Labels 9 := [(1, 3), (2, 8), (3, 5), (4, 6), (4, 7), (5, 8), (6, 8), (7, 8)]

def rep171 : Labels 9 := [(1, 3), (2, 7), (3, 4), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8)]

def rep172 : Labels 9 := [(1, 6), (2, 8), (3, 7), (4, 6), (4, 8), (5, 6), (5, 7), (7, 8)]

def rep173 : Labels 9 := [(1, 4), (2, 7), (3, 6), (4, 8), (5, 6), (5, 7), (6, 8), (7, 8)]

def rep174 : Labels 9 := [(1, 4), (2, 7), (3, 8), (4, 5), (5, 8), (6, 7), (6, 8), (7, 8)]

def rep175 : Labels 9 := [(1, 7), (2, 7), (3, 4), (3, 6), (4, 5), (5, 8), (6, 8), (7, 8)]

def terminal9_160Input : List (Labels 9) := [rep160, rep161, rep162, rep163, rep164, rep165, rep166, rep167, rep168, rep169, rep170, rep171, rep172, rep173, rep174, rep175]
def terminal9_160Selected : List (Labels 9) := []
theorem terminal9_160_usable : TerminalCovers 8 terminal9_160Input terminal9_160Selected := by
  have checked : terminal9_160Input.filter (usableFast 8) = terminal9_160Selected := by
    have disconnected160 : ¬ (graphOf rep160).Connected :=
      disconnected_of_edge_cut rep160 [0, 1] 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable160 : usableFast 8 rep160 = false :=
      unusable_of_disconnected rep160 disconnected160
    have disconnected161 : ¬ (graphOf rep161).Connected :=
      disconnected_of_edge_cut rep161 [0, 1] 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable161 : usableFast 8 rep161 = false :=
      unusable_of_disconnected rep161 disconnected161
    have disconnected162 : ¬ (graphOf rep162).Connected :=
      disconnected_of_edge_cut rep162 [0, 1] 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable162 : usableFast 8 rep162 = false :=
      unusable_of_disconnected rep162 disconnected162
    have disconnected163 : ¬ (graphOf rep163).Connected :=
      disconnected_of_edge_cut rep163 [0, 1] 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable163 : usableFast 8 rep163 = false :=
      unusable_of_disconnected rep163 disconnected163
    have disconnected164 : ¬ (graphOf rep164).Connected :=
      disconnected_of_edge_cut rep164 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable164 : usableFast 8 rep164 = false :=
      unusable_of_disconnected rep164 disconnected164
    have disconnected165 : ¬ (graphOf rep165).Connected :=
      disconnected_of_edge_cut rep165 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable165 : usableFast 8 rep165 = false :=
      unusable_of_disconnected rep165 disconnected165
    have disconnected166 : ¬ (graphOf rep166).Connected :=
      disconnected_of_edge_cut rep166 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable166 : usableFast 8 rep166 = false :=
      unusable_of_disconnected rep166 disconnected166
    have disconnected167 : ¬ (graphOf rep167).Connected :=
      disconnected_of_edge_cut rep167 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable167 : usableFast 8 rep167 = false :=
      unusable_of_disconnected rep167 disconnected167
    have disconnected168 : ¬ (graphOf rep168).Connected :=
      disconnected_of_edge_cut rep168 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable168 : usableFast 8 rep168 = false :=
      unusable_of_disconnected rep168 disconnected168
    have disconnected169 : ¬ (graphOf rep169).Connected :=
      disconnected_of_edge_cut rep169 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable169 : usableFast 8 rep169 = false :=
      unusable_of_disconnected rep169 disconnected169
    have disconnected170 : ¬ (graphOf rep170).Connected :=
      disconnected_of_edge_cut rep170 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable170 : usableFast 8 rep170 = false :=
      unusable_of_disconnected rep170 disconnected170
    have disconnected171 : ¬ (graphOf rep171).Connected :=
      disconnected_of_edge_cut rep171 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable171 : usableFast 8 rep171 = false :=
      unusable_of_disconnected rep171 disconnected171
    have disconnected172 : ¬ (graphOf rep172).Connected :=
      disconnected_of_edge_cut rep172 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable172 : usableFast 8 rep172 = false :=
      unusable_of_disconnected rep172 disconnected172
    have disconnected173 : ¬ (graphOf rep173).Connected :=
      disconnected_of_edge_cut rep173 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable173 : usableFast 8 rep173 = false :=
      unusable_of_disconnected rep173 disconnected173
    have disconnected174 : ¬ (graphOf rep174).Connected :=
      disconnected_of_edge_cut rep174 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable174 : usableFast 8 rep174 = false :=
      unusable_of_disconnected rep174 disconnected174
    have disconnected175 : ¬ (graphOf rep175).Connected :=
      disconnected_of_edge_cut rep175 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have usable175 : usableFast 8 rep175 = false :=
      unusable_of_disconnected rep175 disconnected175
    simp [terminal9_160Input, terminal9_160Selected, usable160, usable161, usable162, usable163, usable164, usable165, usable166, usable167, usable168, usable169, usable170, usable171, usable172, usable173, usable174, usable175]
  rw [← checked]
  exact terminalCovers_filter terminal9_160Input

end AndresRezan.ConnectedCensus.EightOrder9
