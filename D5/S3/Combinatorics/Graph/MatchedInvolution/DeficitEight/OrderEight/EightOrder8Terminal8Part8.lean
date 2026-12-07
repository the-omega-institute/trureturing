/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderEight/EightOrder8Terminal8Part8
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderEight/EightOrder8Terminal8Part8
   mirror-E: none(waiver:deficit-eight-mathematical-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.paper_deficit_eight; instance=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderEight/EightOrder8Terminal8Part8.terminal8_192
   digest: The batch represents exactly the eligible graph isomorphism classes of its input. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderEight.EightOrder8Step0Part0
import D5.S3.Combinatorics.Graph.MatchedInvolution.CutCertificates
import D5.S3.Combinatorics.Graph.MatchedInvolution.TerminalChecks

namespace AndresRezan.ConnectedCensus.EightOrder8

def terminal8_192In : List (Labels 8) := [[(2, 3), (2, 7), (3, 6), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)], [(2, 3), (3, 4), (3, 5), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)], [(2, 4), (3, 5), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)], [(2, 7), (3, 4), (3, 7), (4, 5), (4, 6), (5, 6), (5, 7), (6, 7)], [(2, 6), (3, 5), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)], [(2, 7), (3, 6), (3, 7), (4, 5), (4, 7), (5, 6), (5, 7), (6, 7)], [(2, 7), (3, 4), (3, 5), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)], [(2, 3), (2, 7), (3, 7), (4, 5), (4, 6), (5, 6), (5, 7), (6, 7)]]
def terminal8_192Out : List (Labels 8) := []
theorem terminal8_192 : TerminalCovers 8 terminal8_192In terminal8_192Out := by
  have checked : terminal8_192In.filter (usableFast 8) = terminal8_192Out := by
    have terminal8_192Flag0 : usableFast 8 ([(2, 3), (2, 7), (3, 6), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(2, 3), (2, 7), (3, 6), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)] [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have terminal8_192Flag1 : usableFast 8 ([(2, 3), (3, 4), (3, 5), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(2, 3), (3, 4), (3, 5), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)] [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have terminal8_192Flag2 : usableFast 8 ([(2, 4), (3, 5), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(2, 4), (3, 5), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)] [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have terminal8_192Flag3 : usableFast 8 ([(2, 7), (3, 4), (3, 7), (4, 5), (4, 6), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(2, 7), (3, 4), (3, 7), (4, 5), (4, 6), (5, 6), (5, 7), (6, 7)] [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have terminal8_192Flag4 : usableFast 8 ([(2, 6), (3, 5), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(2, 6), (3, 5), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)] [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have terminal8_192Flag5 : usableFast 8 ([(2, 7), (3, 6), (3, 7), (4, 5), (4, 7), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(2, 7), (3, 6), (3, 7), (4, 5), (4, 7), (5, 6), (5, 7), (6, 7)] [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have terminal8_192Flag6 : usableFast 8 ([(2, 7), (3, 4), (3, 5), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(2, 7), (3, 4), (3, 5), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)] [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have terminal8_192Flag7 : usableFast 8 ([(2, 3), (2, 7), (3, 7), (4, 5), (4, 6), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(2, 3), (2, 7), (3, 7), (4, 5), (4, 6), (5, 6), (5, 7), (6, 7)] [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp [terminal8_192In, terminal8_192Out, terminal8_192Flag0, terminal8_192Flag1, terminal8_192Flag2, terminal8_192Flag3, terminal8_192Flag4, terminal8_192Flag5, terminal8_192Flag6, terminal8_192Flag7]
  rw [← checked]
  exact terminalCovers_filter terminal8_192In

def terminal8_200In : List (Labels 8) := [[(2, 3), (2, 7), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)], [(2, 3), (3, 7), (4, 5), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)], [(2, 5), (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)], [(2, 7), (3, 6), (4, 5), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)], [(0, 6), (1, 7), (2, 7), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)], [(0, 7), (1, 7), (2, 6), (3, 6), (4, 6), (4, 7), (5, 6), (5, 7)], [(0, 6), (1, 6), (2, 7), (3, 7), (4, 7), (5, 6), (5, 7), (6, 7)], [(0, 7), (1, 7), (2, 7), (3, 7), (4, 5), (4, 6), (5, 6), (6, 7)]]
def terminal8_200Out : List (Labels 8) := [[(0, 7), (1, 7), (2, 6), (3, 6), (4, 6), (4, 7), (5, 6), (5, 7)]]
theorem terminal8_200 : TerminalCovers 8 terminal8_200In terminal8_200Out := by
  have checked : terminal8_200In.filter (usableFast 8) = terminal8_200Out := by
    have terminal8_200Flag0 : usableFast 8 ([(2, 3), (2, 7), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(2, 3), (2, 7), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)] [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have terminal8_200Flag1 : usableFast 8 ([(2, 3), (3, 7), (4, 5), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(2, 3), (3, 7), (4, 5), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)] [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have terminal8_200Flag2 : usableFast 8 ([(2, 5), (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(2, 5), (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)] [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have terminal8_200Flag3 : usableFast 8 ([(2, 7), (3, 6), (4, 5), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(2, 7), (3, 6), (4, 5), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)] [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have terminal8_200Flag4 : usableFast 8 ([(0, 6), (1, 7), (2, 7), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)] : Labels 8) = false := by
      exact unusable_of_nonlocal [(0, 6), (1, 7), (2, 7), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)] (by decide +kernel) (by decide +kernel)
    have terminal8_200Flag5 : usableFast 8 ([(0, 7), (1, 7), (2, 6), (3, 6), (4, 6), (4, 7), (5, 6), (5, 7)] : Labels 8) = true := by
      exact usableFast_of_witness [(0, 7), (1, 7), (2, 6), (3, 6), (4, 6), (4, 7), (5, 6), (5, 7)] [1, 0, 3, 2, 5, 4, 6, 7] (by decide +kernel) (by decide +kernel)
    have terminal8_200Flag6 : usableFast 8 ([(0, 6), (1, 6), (2, 7), (3, 7), (4, 7), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_nonlocal [(0, 6), (1, 6), (2, 7), (3, 7), (4, 7), (5, 6), (5, 7), (6, 7)] (by decide +kernel) (by decide +kernel)
    have terminal8_200Flag7 : usableFast 8 ([(0, 7), (1, 7), (2, 7), (3, 7), (4, 5), (4, 6), (5, 6), (6, 7)] : Labels 8) = false := by
      exact unusable_of_nonlocal [(0, 7), (1, 7), (2, 7), (3, 7), (4, 5), (4, 6), (5, 6), (6, 7)] (by decide +kernel) (by decide +kernel)
    simp [terminal8_200In, terminal8_200Out, terminal8_200Flag0, terminal8_200Flag1, terminal8_200Flag2, terminal8_200Flag3, terminal8_200Flag4, terminal8_200Flag5, terminal8_200Flag6, terminal8_200Flag7]
  rw [← checked]
  exact terminalCovers_filter terminal8_200In

def terminal8_208In : List (Labels 8) := [[(0, 7), (1, 7), (2, 7), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)], [(0, 6), (1, 7), (2, 7), (3, 7), (4, 7), (5, 6), (5, 7), (6, 7)], [(1, 7), (2, 7), (3, 7), (4, 5), (4, 6), (5, 6), (5, 7), (6, 7)], [(1, 7), (2, 7), (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)], [(1, 7), (2, 7), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)], [(1, 7), (2, 6), (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)], [(1, 6), (2, 7), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)], [(2, 7), (3, 7), (4, 5), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)]]
def terminal8_208Out : List (Labels 8) := [[(0, 7), (1, 7), (2, 7), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)]]
theorem terminal8_208 : TerminalCovers 8 terminal8_208In terminal8_208Out := by
  have checked : terminal8_208In.filter (usableFast 8) = terminal8_208Out := by
    have terminal8_208Flag0 : usableFast 8 ([(0, 7), (1, 7), (2, 7), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)] : Labels 8) = true := by
      exact usableFast_of_witness [(0, 7), (1, 7), (2, 7), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)] [1, 0, 3, 2, 4, 6, 5, 7] (by decide +kernel) (by decide +kernel)
    have terminal8_208Flag1 : usableFast 8 ([(0, 6), (1, 7), (2, 7), (3, 7), (4, 7), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_nonlocal [(0, 6), (1, 7), (2, 7), (3, 7), (4, 7), (5, 6), (5, 7), (6, 7)] (by decide +kernel) (by decide +kernel)
    have terminal8_208Flag2 : usableFast 8 ([(1, 7), (2, 7), (3, 7), (4, 5), (4, 6), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(1, 7), (2, 7), (3, 7), (4, 5), (4, 6), (5, 6), (5, 7), (6, 7)] [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have terminal8_208Flag3 : usableFast 8 ([(1, 7), (2, 7), (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(1, 7), (2, 7), (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)] [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have terminal8_208Flag4 : usableFast 8 ([(1, 7), (2, 7), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(1, 7), (2, 7), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)] [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have terminal8_208Flag5 : usableFast 8 ([(1, 7), (2, 6), (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(1, 7), (2, 6), (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)] [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have terminal8_208Flag6 : usableFast 8 ([(1, 6), (2, 7), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(1, 6), (2, 7), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)] [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have terminal8_208Flag7 : usableFast 8 ([(2, 7), (3, 7), (4, 5), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(2, 7), (3, 7), (4, 5), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)] [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp [terminal8_208In, terminal8_208Out, terminal8_208Flag0, terminal8_208Flag1, terminal8_208Flag2, terminal8_208Flag3, terminal8_208Flag4, terminal8_208Flag5, terminal8_208Flag6, terminal8_208Flag7]
  rw [← checked]
  exact terminalCovers_filter terminal8_208In

end AndresRezan.ConnectedCensus.EightOrder8
