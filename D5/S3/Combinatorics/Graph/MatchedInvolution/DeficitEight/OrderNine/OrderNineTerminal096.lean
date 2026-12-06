/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderNine/OrderNineTerminal096
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderNine/OrderNineTerminal096
   mirror-E: none(waiver:deficit-eight-mathematical-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.paper_deficit_eight; instance=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderNine/OrderNineTerminal096.terminal9_96_usable
   digest: The checked terminal filter selects precisely the usable connected representatives in the indicated batch. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.TerminalChecks

namespace AndresRezan.ConnectedCensus.EightOrder9

def rep96 : Labels 9 := [(1, 8), (2, 7), (3, 6), (3, 8), (4, 5), (4, 8), (5, 7), (6, 7)]

private theorem disconnected96 : ¬ (graphOf rep96).Connected :=
  disconnected_of_edge_cut rep96 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem usable96 : usableFast 8 rep96 = false :=
  unusable_of_disconnected rep96 disconnected96

def rep97 : Labels 9 := [(1, 3), (2, 7), (3, 8), (4, 5), (4, 7), (5, 8), (6, 7), (6, 8)]

private theorem disconnected97 : ¬ (graphOf rep97).Connected :=
  disconnected_of_edge_cut rep97 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem usable97 : usableFast 8 rep97 = false :=
  unusable_of_disconnected rep97 disconnected97

def rep98 : Labels 9 := [(1, 4), (2, 3), (3, 8), (4, 7), (5, 7), (5, 8), (6, 7), (6, 8)]

private theorem disconnected98 : ¬ (graphOf rep98).Connected :=
  disconnected_of_edge_cut rep98 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem usable98 : usableFast 8 rep98 = false :=
  unusable_of_disconnected rep98 disconnected98

def rep99 : Labels 9 := [(1, 7), (2, 6), (3, 8), (4, 5), (4, 7), (5, 6), (6, 8), (7, 8)]

private theorem disconnected99 : ¬ (graphOf rep99).Connected :=
  disconnected_of_edge_cut rep99 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem usable99 : usableFast 8 rep99 = false :=
  unusable_of_disconnected rep99 disconnected99

def rep100 : Labels 9 := [(1, 4), (2, 7), (3, 8), (4, 8), (5, 6), (5, 7), (6, 8), (7, 8)]

private theorem disconnected100 : ¬ (graphOf rep100).Connected :=
  disconnected_of_edge_cut rep100 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem usable100 : usableFast 8 rep100 = false :=
  unusable_of_disconnected rep100 disconnected100

def rep101 : Labels 9 := [(1, 4), (2, 6), (3, 7), (4, 8), (5, 6), (5, 8), (6, 7), (7, 8)]

private theorem disconnected101 : ¬ (graphOf rep101).Connected :=
  disconnected_of_edge_cut rep101 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem usable101 : usableFast 8 rep101 = false :=
  unusable_of_disconnected rep101 disconnected101

def rep102 : Labels 9 := [(1, 4), (2, 7), (3, 6), (4, 5), (5, 8), (6, 7), (6, 8), (7, 8)]

private theorem disconnected102 : ¬ (graphOf rep102).Connected :=
  disconnected_of_edge_cut rep102 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem usable102 : usableFast 8 rep102 = false :=
  unusable_of_disconnected rep102 disconnected102

def rep103 : Labels 9 := [(1, 4), (2, 5), (3, 8), (4, 7), (5, 8), (6, 7), (6, 8), (7, 8)]

private theorem disconnected103 : ¬ (graphOf rep103).Connected :=
  disconnected_of_edge_cut rep103 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem usable103 : usableFast 8 rep103 = false :=
  unusable_of_disconnected rep103 disconnected103

def rep104 : Labels 9 := [(1, 8), (2, 7), (3, 6), (4, 5), (5, 7), (5, 8), (6, 7), (6, 8)]

private theorem disconnected104 : ¬ (graphOf rep104).Connected :=
  disconnected_of_edge_cut rep104 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem usable104 : usableFast 8 rep104 = false :=
  unusable_of_disconnected rep104 disconnected104

def rep105 : Labels 9 := [(1, 5), (2, 7), (3, 6), (4, 8), (5, 8), (6, 7), (6, 8), (7, 8)]

private theorem disconnected105 : ¬ (graphOf rep105).Connected :=
  disconnected_of_edge_cut rep105 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem usable105 : usableFast 8 rep105 = false :=
  unusable_of_disconnected rep105 disconnected105

def rep106 : Labels 9 := [(1, 4), (2, 3), (3, 7), (4, 7), (5, 6), (5, 8), (6, 8), (7, 8)]

private theorem disconnected106 : ¬ (graphOf rep106).Connected :=
  disconnected_of_edge_cut rep106 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem usable106 : usableFast 8 rep106 = false :=
  unusable_of_disconnected rep106 disconnected106

def rep107 : Labels 9 := [(1, 4), (2, 3), (3, 8), (4, 8), (5, 6), (5, 7), (6, 8), (7, 8)]

private theorem disconnected107 : ¬ (graphOf rep107).Connected :=
  disconnected_of_edge_cut rep107 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem usable107 : usableFast 8 rep107 = false :=
  unusable_of_disconnected rep107 disconnected107

def rep108 : Labels 9 := [(1, 3), (2, 4), (3, 5), (4, 8), (5, 8), (6, 7), (6, 8), (7, 8)]

private theorem disconnected108 : ¬ (graphOf rep108).Connected :=
  disconnected_of_edge_cut rep108 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem usable108 : usableFast 8 rep108 = false :=
  unusable_of_disconnected rep108 disconnected108

def rep109 : Labels 9 := [(1, 5), (2, 4), (3, 7), (4, 8), (5, 8), (6, 7), (6, 8), (7, 8)]

private theorem disconnected109 : ¬ (graphOf rep109).Connected :=
  disconnected_of_edge_cut rep109 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem usable109 : usableFast 8 rep109 = false :=
  unusable_of_disconnected rep109 disconnected109

def rep110 : Labels 9 := [(1, 5), (2, 4), (3, 6), (4, 8), (5, 7), (6, 7), (6, 8), (7, 8)]

private theorem disconnected110 : ¬ (graphOf rep110).Connected :=
  disconnected_of_edge_cut rep110 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem usable110 : usableFast 8 rep110 = false :=
  unusable_of_disconnected rep110 disconnected110

def rep111 : Labels 9 := [(1, 2), (3, 4), (3, 5), (4, 8), (5, 7), (6, 7), (6, 8), (7, 8)]

private theorem disconnected111 : ¬ (graphOf rep111).Connected :=
  disconnected_of_edge_cut rep111 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem usable111 : usableFast 8 rep111 = false :=
  unusable_of_disconnected rep111 disconnected111

def terminal9_96Input : List (Labels 9) := [rep96, rep97, rep98, rep99, rep100, rep101, rep102, rep103, rep104, rep105, rep106, rep107, rep108, rep109, rep110, rep111]
def terminal9_96Selected : List (Labels 9) := []
theorem terminal9_96_usable : terminal9_96Input.filter (usableFast 8) = terminal9_96Selected := by
  simp [terminal9_96Input, terminal9_96Selected, usable96, usable97, usable98, usable99, usable100, usable101, usable102, usable103, usable104, usable105, usable106, usable107, usable108, usable109, usable110, usable111]

end AndresRezan.ConnectedCensus.EightOrder9
