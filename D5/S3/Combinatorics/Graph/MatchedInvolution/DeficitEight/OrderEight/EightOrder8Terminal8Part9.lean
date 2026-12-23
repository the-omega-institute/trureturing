/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderEight/EightOrder8Terminal8Part9
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderEight/EightOrder8Terminal8Part9
   mirror-E: none(waiver:deficit-eight-mathematical-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.paper_deficit_eight; instance=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderEight/EightOrder8Terminal8Part9.terminal8_216
   digest: The batch represents exactly the eligible graph isomorphism classes of its input. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderEight.EightOrder8Step0Part0
import D5.S3.Combinatorics.Graph.MatchedInvolution.CutCertificates
import D5.S3.Combinatorics.Graph.MatchedInvolution.TerminalChecks

namespace AndresRezan.ConnectedCensus.EightOrder8

def terminal8_216In : List (Labels 8) := [[(2, 6), (2, 7), (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)], [(2, 7), (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)], [(0, 7), (1, 7), (2, 7), (3, 7), (4, 7), (5, 6), (5, 7), (6, 7)], [(3, 5), (3, 6), (3, 7), (4, 5), (4, 6), (4, 7), (5, 7), (6, 7)], [(3, 6), (3, 7), (4, 5), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)]]
def terminal8_216Out : List (Labels 8) := []
theorem terminal8_216 : TerminalCovers 8 terminal8_216In terminal8_216Out := by
  have checked : terminal8_216In.filter (usableFast 8) = terminal8_216Out := by
    have terminal8_216Flag0 : usableFast 8 ([(2, 6), (2, 7), (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(2, 6), (2, 7), (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)] [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have terminal8_216Flag1 : usableFast 8 ([(2, 7), (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(2, 7), (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)] [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have terminal8_216Flag2 : usableFast 8 ([(0, 7), (1, 7), (2, 7), (3, 7), (4, 7), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_nonlocal [(0, 7), (1, 7), (2, 7), (3, 7), (4, 7), (5, 6), (5, 7), (6, 7)] (by decide +kernel) (by decide +kernel)
    have terminal8_216Flag3 : usableFast 8 ([(3, 5), (3, 6), (3, 7), (4, 5), (4, 6), (4, 7), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(3, 5), (3, 6), (3, 7), (4, 5), (4, 6), (4, 7), (5, 7), (6, 7)] [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have terminal8_216Flag4 : usableFast 8 ([(3, 6), (3, 7), (4, 5), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(3, 6), (3, 7), (4, 5), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)] [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp [terminal8_216In, terminal8_216Out, terminal8_216Flag0, terminal8_216Flag1, terminal8_216Flag2, terminal8_216Flag3, terminal8_216Flag4]
  rw [← checked]
  exact terminalCovers_filter terminal8_216In

end AndresRezan.ConnectedCensus.EightOrder8
