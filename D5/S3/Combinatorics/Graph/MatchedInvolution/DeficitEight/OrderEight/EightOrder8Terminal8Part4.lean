/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderEight/EightOrder8Terminal8Part4
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderEight/EightOrder8Terminal8Part4
   mirror-E: none(waiver:deficit-eight-mathematical-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.paper_deficit_eight; instance=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderEight/EightOrder8Terminal8Part4.terminal8_96
   digest: The batch represents exactly the eligible graph isomorphism classes of its input. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderEight.EightOrder8Step0Part0
import D5.S3.Combinatorics.Graph.MatchedInvolution.CutCertificates
import D5.S3.Combinatorics.Graph.MatchedInvolution.TerminalChecks

namespace AndresRezan.ConnectedCensus.EightOrder8

def terminal8_96In : List (Labels 8) := [[(0, 5), (1, 5), (2, 7), (3, 7), (4, 6), (4, 7), (5, 6), (6, 7)], [(0, 7), (1, 7), (2, 6), (3, 6), (4, 5), (4, 7), (5, 6), (6, 7)], [(0, 6), (1, 6), (2, 7), (3, 4), (3, 7), (4, 7), (5, 6), (5, 7)], [(0, 6), (1, 6), (2, 7), (3, 7), (4, 5), (4, 7), (5, 7), (6, 7)], [(0, 3), (1, 7), (2, 7), (3, 6), (4, 6), (4, 7), (5, 6), (5, 7)], [(0, 4), (1, 6), (2, 6), (3, 7), (4, 7), (5, 6), (5, 7), (6, 7)], [(0, 5), (1, 7), (2, 7), (3, 6), (4, 6), (5, 6), (5, 7), (6, 7)], [(0, 1), (2, 7), (3, 7), (4, 5), (4, 6), (5, 6), (5, 7), (6, 7)]]
def terminal8_96Out : List (Labels 8) := []
theorem terminal8_96 : TerminalCovers 8 terminal8_96In terminal8_96Out := by
  have checked : terminal8_96In.filter (usableFast 8) = terminal8_96Out := by
    have terminal8_96Flag0 : usableFast 8 ([(0, 5), (1, 5), (2, 7), (3, 7), (4, 6), (4, 7), (5, 6), (6, 7)] : Labels 8) = false := by
      exact unusable_of_nonlocal [(0, 5), (1, 5), (2, 7), (3, 7), (4, 6), (4, 7), (5, 6), (6, 7)] (by decide +kernel) (by decide +kernel)
    have terminal8_96Flag1 : usableFast 8 ([(0, 7), (1, 7), (2, 6), (3, 6), (4, 5), (4, 7), (5, 6), (6, 7)] : Labels 8) = false := by
      exact unusable_of_nonlocal [(0, 7), (1, 7), (2, 6), (3, 6), (4, 5), (4, 7), (5, 6), (6, 7)] (by decide +kernel) (by decide +kernel)
    have terminal8_96Flag2 : usableFast 8 ([(0, 6), (1, 6), (2, 7), (3, 4), (3, 7), (4, 7), (5, 6), (5, 7)] : Labels 8) = false := by
      exact unusable_of_nonlocal [(0, 6), (1, 6), (2, 7), (3, 4), (3, 7), (4, 7), (5, 6), (5, 7)] (by decide +kernel) (by decide +kernel)
    have terminal8_96Flag3 : usableFast 8 ([(0, 6), (1, 6), (2, 7), (3, 7), (4, 5), (4, 7), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_nonlocal [(0, 6), (1, 6), (2, 7), (3, 7), (4, 5), (4, 7), (5, 7), (6, 7)] (by decide +kernel) (by decide +kernel)
    have terminal8_96Flag4 : usableFast 8 ([(0, 3), (1, 7), (2, 7), (3, 6), (4, 6), (4, 7), (5, 6), (5, 7)] : Labels 8) = false := by
      exact unusable_of_nonlocal [(0, 3), (1, 7), (2, 7), (3, 6), (4, 6), (4, 7), (5, 6), (5, 7)] (by decide +kernel) (by decide +kernel)
    have terminal8_96Flag5 : usableFast 8 ([(0, 4), (1, 6), (2, 6), (3, 7), (4, 7), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_nonlocal [(0, 4), (1, 6), (2, 6), (3, 7), (4, 7), (5, 6), (5, 7), (6, 7)] (by decide +kernel) (by decide +kernel)
    have terminal8_96Flag6 : usableFast 8 ([(0, 5), (1, 7), (2, 7), (3, 6), (4, 6), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_nonlocal [(0, 5), (1, 7), (2, 7), (3, 6), (4, 6), (5, 6), (5, 7), (6, 7)] (by decide +kernel) (by decide +kernel)
    have terminal8_96Flag7 : usableFast 8 ([(0, 1), (2, 7), (3, 7), (4, 5), (4, 6), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(0, 1), (2, 7), (3, 7), (4, 5), (4, 6), (5, 6), (5, 7), (6, 7)] [0, 1] 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp [terminal8_96In, terminal8_96Out, terminal8_96Flag0, terminal8_96Flag1, terminal8_96Flag2, terminal8_96Flag3, terminal8_96Flag4, terminal8_96Flag5, terminal8_96Flag6, terminal8_96Flag7]
  rw [← checked]
  exact terminalCovers_filter terminal8_96In

def terminal8_104In : List (Labels 8) := [[(0, 1), (2, 7), (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)], [(0, 1), (2, 7), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)], [(0, 1), (2, 7), (3, 6), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)], [(0, 5), (1, 5), (2, 5), (3, 6), (3, 7), (4, 6), (4, 7), (6, 7)], [(0, 7), (1, 7), (2, 7), (3, 4), (3, 5), (4, 6), (5, 6), (6, 7)], [(0, 7), (1, 7), (2, 7), (3, 4), (3, 6), (4, 6), (5, 6), (5, 7)], [(0, 5), (1, 7), (2, 7), (3, 7), (4, 5), (4, 6), (5, 6), (6, 7)], [(0, 6), (1, 6), (2, 6), (3, 7), (4, 5), (4, 7), (5, 7), (6, 7)]]
def terminal8_104Out : List (Labels 8) := []
theorem terminal8_104 : TerminalCovers 8 terminal8_104In terminal8_104Out := by
  have checked : terminal8_104In.filter (usableFast 8) = terminal8_104Out := by
    have terminal8_104Flag0 : usableFast 8 ([(0, 1), (2, 7), (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(0, 1), (2, 7), (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)] [0, 1] 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have terminal8_104Flag1 : usableFast 8 ([(0, 1), (2, 7), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(0, 1), (2, 7), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)] [0, 1] 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have terminal8_104Flag2 : usableFast 8 ([(0, 1), (2, 7), (3, 6), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(0, 1), (2, 7), (3, 6), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)] [0, 1] 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have terminal8_104Flag3 : usableFast 8 ([(0, 5), (1, 5), (2, 5), (3, 6), (3, 7), (4, 6), (4, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(0, 5), (1, 5), (2, 5), (3, 6), (3, 7), (4, 6), (4, 7), (6, 7)] [0, 1, 2, 5] 0 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have terminal8_104Flag4 : usableFast 8 ([(0, 7), (1, 7), (2, 7), (3, 4), (3, 5), (4, 6), (5, 6), (6, 7)] : Labels 8) = false := by
      exact unusable_of_nonlocal [(0, 7), (1, 7), (2, 7), (3, 4), (3, 5), (4, 6), (5, 6), (6, 7)] (by decide +kernel) (by decide +kernel)
    have terminal8_104Flag5 : usableFast 8 ([(0, 7), (1, 7), (2, 7), (3, 4), (3, 6), (4, 6), (5, 6), (5, 7)] : Labels 8) = false := by
      exact unusable_of_nonlocal [(0, 7), (1, 7), (2, 7), (3, 4), (3, 6), (4, 6), (5, 6), (5, 7)] (by decide +kernel) (by decide +kernel)
    have terminal8_104Flag6 : usableFast 8 ([(0, 5), (1, 7), (2, 7), (3, 7), (4, 5), (4, 6), (5, 6), (6, 7)] : Labels 8) = false := by
      exact unusable_of_nonlocal [(0, 5), (1, 7), (2, 7), (3, 7), (4, 5), (4, 6), (5, 6), (6, 7)] (by decide +kernel) (by decide +kernel)
    have terminal8_104Flag7 : usableFast 8 ([(0, 6), (1, 6), (2, 6), (3, 7), (4, 5), (4, 7), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_nonlocal [(0, 6), (1, 6), (2, 6), (3, 7), (4, 5), (4, 7), (5, 7), (6, 7)] (by decide +kernel) (by decide +kernel)
    simp [terminal8_104In, terminal8_104Out, terminal8_104Flag0, terminal8_104Flag1, terminal8_104Flag2, terminal8_104Flag3, terminal8_104Flag4, terminal8_104Flag5, terminal8_104Flag6, terminal8_104Flag7]
  rw [← checked]
  exact terminalCovers_filter terminal8_104In

def terminal8_112In : List (Labels 8) := [[(0, 7), (1, 7), (2, 7), (3, 4), (3, 6), (4, 5), (5, 7), (6, 7)], [(0, 6), (1, 7), (2, 7), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)], [(0, 4), (1, 7), (2, 7), (3, 7), (4, 6), (5, 6), (5, 7), (6, 7)], [(0, 6), (1, 5), (2, 7), (3, 7), (4, 7), (5, 6), (5, 7), (6, 7)], [(0, 4), (1, 7), (2, 7), (3, 7), (4, 7), (5, 6), (5, 7), (6, 7)], [(1, 2), (1, 3), (2, 3), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)], [(1, 2), (1, 3), (2, 6), (3, 6), (4, 5), (4, 7), (5, 7), (6, 7)], [(1, 2), (1, 7), (2, 7), (3, 4), (3, 6), (4, 6), (5, 6), (5, 7)]]
def terminal8_112Out : List (Labels 8) := []
theorem terminal8_112 : TerminalCovers 8 terminal8_112In terminal8_112Out := by
  have checked : terminal8_112In.filter (usableFast 8) = terminal8_112Out := by
    have terminal8_112Flag0 : usableFast 8 ([(0, 7), (1, 7), (2, 7), (3, 4), (3, 6), (4, 5), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_nonlocal [(0, 7), (1, 7), (2, 7), (3, 4), (3, 6), (4, 5), (5, 7), (6, 7)] (by decide +kernel) (by decide +kernel)
    have terminal8_112Flag1 : usableFast 8 ([(0, 6), (1, 7), (2, 7), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_nonlocal [(0, 6), (1, 7), (2, 7), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)] (by decide +kernel) (by decide +kernel)
    have terminal8_112Flag2 : usableFast 8 ([(0, 4), (1, 7), (2, 7), (3, 7), (4, 6), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_nonlocal [(0, 4), (1, 7), (2, 7), (3, 7), (4, 6), (5, 6), (5, 7), (6, 7)] (by decide +kernel) (by decide +kernel)
    have terminal8_112Flag3 : usableFast 8 ([(0, 6), (1, 5), (2, 7), (3, 7), (4, 7), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_nonlocal [(0, 6), (1, 5), (2, 7), (3, 7), (4, 7), (5, 6), (5, 7), (6, 7)] (by decide +kernel) (by decide +kernel)
    have terminal8_112Flag4 : usableFast 8 ([(0, 4), (1, 7), (2, 7), (3, 7), (4, 7), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_nonlocal [(0, 4), (1, 7), (2, 7), (3, 7), (4, 7), (5, 6), (5, 7), (6, 7)] (by decide +kernel) (by decide +kernel)
    have terminal8_112Flag5 : usableFast 8 ([(1, 2), (1, 3), (2, 3), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(1, 2), (1, 3), (2, 3), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)] [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have terminal8_112Flag6 : usableFast 8 ([(1, 2), (1, 3), (2, 6), (3, 6), (4, 5), (4, 7), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(1, 2), (1, 3), (2, 6), (3, 6), (4, 5), (4, 7), (5, 7), (6, 7)] [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have terminal8_112Flag7 : usableFast 8 ([(1, 2), (1, 7), (2, 7), (3, 4), (3, 6), (4, 6), (5, 6), (5, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(1, 2), (1, 7), (2, 7), (3, 4), (3, 6), (4, 6), (5, 6), (5, 7)] [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp [terminal8_112In, terminal8_112Out, terminal8_112Flag0, terminal8_112Flag1, terminal8_112Flag2, terminal8_112Flag3, terminal8_112Flag4, terminal8_112Flag5, terminal8_112Flag6, terminal8_112Flag7]
  rw [← checked]
  exact terminalCovers_filter terminal8_112In

end AndresRezan.ConnectedCensus.EightOrder8
