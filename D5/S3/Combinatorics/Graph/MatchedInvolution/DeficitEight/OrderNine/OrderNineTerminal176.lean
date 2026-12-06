/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderNine/OrderNineTerminal176
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderNine/OrderNineTerminal176
   mirror-E: none(waiver:deficit-eight-mathematical-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.paper_deficit_eight; instance=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderNine/OrderNineTerminal176.terminal9_176_usable
   digest: The checked terminal filter selects precisely the usable connected representatives in the indicated batch. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.TerminalChecks

namespace AndresRezan.ConnectedCensus.EightOrder9

def rep176 : Labels 9 := [(1, 3), (2, 3), (4, 5), (4, 8), (5, 7), (6, 7), (6, 8), (7, 8)]

private theorem disconnected176 : ¬ (graphOf rep176).Connected :=
  disconnected_of_edge_cut rep176 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem usable176 : usableFast 8 rep176 = false :=
  unusable_of_disconnected rep176 disconnected176

def rep177 : Labels 9 := [(1, 7), (2, 7), (3, 4), (3, 7), (4, 8), (5, 6), (5, 8), (6, 8)]

private theorem disconnected177 : ¬ (graphOf rep177).Connected :=
  disconnected_of_edge_cut rep177 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem usable177 : usableFast 8 rep177 = false :=
  unusable_of_disconnected rep177 disconnected177

def rep178 : Labels 9 := [(1, 7), (2, 7), (3, 4), (3, 5), (4, 8), (5, 8), (6, 7), (6, 8)]

private theorem disconnected178 : ¬ (graphOf rep178).Connected :=
  disconnected_of_edge_cut rep178 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem usable178 : usableFast 8 rep178 = false :=
  unusable_of_disconnected rep178 disconnected178

def rep179 : Labels 9 := [(1, 8), (2, 8), (3, 4), (3, 5), (4, 7), (5, 6), (6, 8), (7, 8)]

private theorem disconnected179 : ¬ (graphOf rep179).Connected :=
  disconnected_of_edge_cut rep179 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem usable179 : usableFast 8 rep179 = false :=
  unusable_of_disconnected rep179 disconnected179

def rep180 : Labels 9 := [(1, 6), (2, 6), (3, 7), (4, 6), (4, 8), (5, 7), (5, 8), (7, 8)]

private theorem disconnected180 : ¬ (graphOf rep180).Connected :=
  disconnected_of_edge_cut rep180 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem usable180 : usableFast 8 rep180 = false :=
  unusable_of_disconnected rep180 disconnected180

def rep181 : Labels 9 := [(1, 6), (2, 6), (3, 7), (4, 5), (4, 7), (5, 8), (6, 8), (7, 8)]

private theorem disconnected181 : ¬ (graphOf rep181).Connected :=
  disconnected_of_edge_cut rep181 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem usable181 : usableFast 8 rep181 = false :=
  unusable_of_disconnected rep181 disconnected181

def rep182 : Labels 9 := [(1, 7), (2, 8), (3, 8), (4, 5), (4, 6), (5, 7), (6, 8), (7, 8)]

private theorem disconnected182 : ¬ (graphOf rep182).Connected :=
  disconnected_of_edge_cut rep182 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem usable182 : usableFast 8 rep182 = false :=
  unusable_of_disconnected rep182 disconnected182

def rep183 : Labels 9 := [(1, 4), (2, 6), (3, 6), (4, 7), (5, 7), (5, 8), (6, 8), (7, 8)]

private theorem disconnected183 : ¬ (graphOf rep183).Connected :=
  disconnected_of_edge_cut rep183 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem usable183 : usableFast 8 rep183 = false :=
  unusable_of_disconnected rep183 disconnected183

def rep184 : Labels 9 := [(1, 4), (2, 8), (3, 8), (4, 7), (5, 6), (5, 7), (6, 8), (7, 8)]

private theorem disconnected184 : ¬ (graphOf rep184).Connected :=
  disconnected_of_edge_cut rep184 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem usable184 : usableFast 8 rep184 = false :=
  unusable_of_disconnected rep184 disconnected184

def rep185 : Labels 9 := [(1, 4), (2, 8), (3, 8), (4, 5), (5, 7), (6, 7), (6, 8), (7, 8)]

private theorem disconnected185 : ¬ (graphOf rep185).Connected :=
  disconnected_of_edge_cut rep185 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem usable185 : usableFast 8 rep185 = false :=
  unusable_of_disconnected rep185 disconnected185

def rep186 : Labels 9 := [(1, 3), (2, 3), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8)]

private theorem disconnected186 : ¬ (graphOf rep186).Connected :=
  disconnected_of_edge_cut rep186 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem usable186 : usableFast 8 rep186 = false :=
  unusable_of_disconnected rep186 disconnected186

def rep187 : Labels 9 := [(1, 6), (2, 6), (3, 7), (4, 7), (4, 8), (5, 7), (5, 8), (6, 8)]

private theorem disconnected187 : ¬ (graphOf rep187).Connected :=
  disconnected_of_edge_cut rep187 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem usable187 : usableFast 8 rep187 = false :=
  unusable_of_disconnected rep187 disconnected187

def rep188 : Labels 9 := [(1, 7), (2, 7), (3, 8), (4, 5), (4, 6), (5, 8), (6, 8), (7, 8)]

private theorem disconnected188 : ¬ (graphOf rep188).Connected :=
  disconnected_of_edge_cut rep188 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem usable188 : usableFast 8 rep188 = false :=
  unusable_of_disconnected rep188 disconnected188

def rep189 : Labels 9 := [(1, 4), (2, 4), (3, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]

private theorem disconnected189 : ¬ (graphOf rep189).Connected :=
  disconnected_of_edge_cut rep189 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem usable189 : usableFast 8 rep189 = false :=
  unusable_of_disconnected rep189 disconnected189

def rep190 : Labels 9 := [(1, 4), (2, 4), (3, 6), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]

private theorem disconnected190 : ¬ (graphOf rep190).Connected :=
  disconnected_of_edge_cut rep190 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem usable190 : usableFast 8 rep190 = false :=
  unusable_of_disconnected rep190 disconnected190

def rep191 : Labels 9 := [(1, 3), (2, 3), (4, 7), (4, 8), (5, 6), (5, 8), (6, 8), (7, 8)]

private theorem disconnected191 : ¬ (graphOf rep191).Connected :=
  disconnected_of_edge_cut rep191 [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem usable191 : usableFast 8 rep191 = false :=
  unusable_of_disconnected rep191 disconnected191

def terminal9_176Input : List (Labels 9) := [rep176, rep177, rep178, rep179, rep180, rep181, rep182, rep183, rep184, rep185, rep186, rep187, rep188, rep189, rep190, rep191]
def terminal9_176Selected : List (Labels 9) := []
theorem terminal9_176_usable : terminal9_176Input.filter (usableFast 8) = terminal9_176Selected := by
  simp [terminal9_176Input, terminal9_176Selected, usable176, usable177, usable178, usable179, usable180, usable181, usable182, usable183, usable184, usable185, usable186, usable187, usable188, usable189, usable190, usable191]

end AndresRezan.ConnectedCensus.EightOrder9
