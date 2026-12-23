/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderEight/EightOrder8Terminal8Part5
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderEight/EightOrder8Terminal8Part5
   mirror-E: none(waiver:deficit-eight-mathematical-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.paper_deficit_eight; instance=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderEight/EightOrder8Terminal8Part5.terminal8_120
   digest: The batch represents exactly the eligible graph isomorphism classes of its input. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderEight.EightOrder8Step0Part0
import D5.S3.Combinatorics.Graph.MatchedInvolution.CutCertificates
import D5.S3.Combinatorics.Graph.MatchedInvolution.TerminalChecks

namespace AndresRezan.ConnectedCensus.EightOrder8

def terminal8_120In : List (Labels 8) := [[(1, 5), (2, 3), (2, 6), (3, 6), (4, 5), (4, 7), (5, 7), (6, 7)], [(1, 7), (2, 3), (2, 6), (3, 6), (4, 5), (4, 7), (5, 7), (6, 7)], [(1, 2), (1, 4), (2, 3), (3, 7), (4, 6), (5, 6), (5, 7), (6, 7)], [(1, 2), (1, 4), (2, 3), (3, 7), (4, 7), (5, 6), (5, 7), (6, 7)], [(1, 5), (2, 3), (2, 5), (3, 6), (4, 6), (4, 7), (5, 7), (6, 7)], [(1, 6), (2, 3), (2, 6), (3, 7), (4, 5), (4, 7), (5, 7), (6, 7)], [(1, 2), (2, 5), (3, 5), (3, 6), (4, 6), (4, 7), (5, 7), (6, 7)], [(1, 2), (2, 6), (3, 4), (3, 7), (4, 7), (5, 6), (5, 7), (6, 7)]]
def terminal8_120Out : List (Labels 8) := []
theorem terminal8_120 : TerminalCovers 8 terminal8_120In terminal8_120Out := by
  have checked : terminal8_120In.filter (usableFast 8) = terminal8_120Out := by
    have terminal8_120Flag0 : usableFast 8 ([(1, 5), (2, 3), (2, 6), (3, 6), (4, 5), (4, 7), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(1, 5), (2, 3), (2, 6), (3, 6), (4, 5), (4, 7), (5, 7), (6, 7)] [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have terminal8_120Flag1 : usableFast 8 ([(1, 7), (2, 3), (2, 6), (3, 6), (4, 5), (4, 7), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(1, 7), (2, 3), (2, 6), (3, 6), (4, 5), (4, 7), (5, 7), (6, 7)] [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have terminal8_120Flag2 : usableFast 8 ([(1, 2), (1, 4), (2, 3), (3, 7), (4, 6), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(1, 2), (1, 4), (2, 3), (3, 7), (4, 6), (5, 6), (5, 7), (6, 7)] [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have terminal8_120Flag3 : usableFast 8 ([(1, 2), (1, 4), (2, 3), (3, 7), (4, 7), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(1, 2), (1, 4), (2, 3), (3, 7), (4, 7), (5, 6), (5, 7), (6, 7)] [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have terminal8_120Flag4 : usableFast 8 ([(1, 5), (2, 3), (2, 5), (3, 6), (4, 6), (4, 7), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(1, 5), (2, 3), (2, 5), (3, 6), (4, 6), (4, 7), (5, 7), (6, 7)] [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have terminal8_120Flag5 : usableFast 8 ([(1, 6), (2, 3), (2, 6), (3, 7), (4, 5), (4, 7), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(1, 6), (2, 3), (2, 6), (3, 7), (4, 5), (4, 7), (5, 7), (6, 7)] [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have terminal8_120Flag6 : usableFast 8 ([(1, 2), (2, 5), (3, 5), (3, 6), (4, 6), (4, 7), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(1, 2), (2, 5), (3, 5), (3, 6), (4, 6), (4, 7), (5, 7), (6, 7)] [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have terminal8_120Flag7 : usableFast 8 ([(1, 2), (2, 6), (3, 4), (3, 7), (4, 7), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(1, 2), (2, 6), (3, 4), (3, 7), (4, 7), (5, 6), (5, 7), (6, 7)] [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp [terminal8_120In, terminal8_120Out, terminal8_120Flag0, terminal8_120Flag1, terminal8_120Flag2, terminal8_120Flag3, terminal8_120Flag4, terminal8_120Flag5, terminal8_120Flag6, terminal8_120Flag7]
  rw [← checked]
  exact terminalCovers_filter terminal8_120In

def terminal8_128In : List (Labels 8) := [[(1, 2), (2, 3), (3, 5), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)], [(1, 5), (2, 4), (3, 6), (3, 7), (4, 5), (4, 7), (5, 6), (6, 7)], [(1, 6), (2, 5), (3, 4), (3, 7), (4, 7), (5, 6), (5, 7), (6, 7)], [(1, 3), (2, 7), (3, 7), (4, 5), (4, 6), (5, 6), (5, 7), (6, 7)], [(1, 2), (1, 3), (2, 7), (3, 6), (4, 5), (4, 7), (5, 6), (6, 7)], [(1, 4), (1, 7), (2, 3), (2, 7), (3, 6), (4, 6), (5, 6), (5, 7)], [(1, 2), (1, 3), (2, 7), (3, 6), (4, 6), (4, 7), (5, 6), (5, 7)], [(1, 7), (2, 5), (2, 6), (3, 4), (3, 6), (4, 7), (5, 7), (6, 7)]]
def terminal8_128Out : List (Labels 8) := []
theorem terminal8_128 : TerminalCovers 8 terminal8_128In terminal8_128Out := by
  have checked : terminal8_128In.filter (usableFast 8) = terminal8_128Out := by
    have terminal8_128Flag0 : usableFast 8 ([(1, 2), (2, 3), (3, 5), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(1, 2), (2, 3), (3, 5), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)] [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have terminal8_128Flag1 : usableFast 8 ([(1, 5), (2, 4), (3, 6), (3, 7), (4, 5), (4, 7), (5, 6), (6, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(1, 5), (2, 4), (3, 6), (3, 7), (4, 5), (4, 7), (5, 6), (6, 7)] [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have terminal8_128Flag2 : usableFast 8 ([(1, 6), (2, 5), (3, 4), (3, 7), (4, 7), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(1, 6), (2, 5), (3, 4), (3, 7), (4, 7), (5, 6), (5, 7), (6, 7)] [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have terminal8_128Flag3 : usableFast 8 ([(1, 3), (2, 7), (3, 7), (4, 5), (4, 6), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(1, 3), (2, 7), (3, 7), (4, 5), (4, 6), (5, 6), (5, 7), (6, 7)] [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have terminal8_128Flag4 : usableFast 8 ([(1, 2), (1, 3), (2, 7), (3, 6), (4, 5), (4, 7), (5, 6), (6, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(1, 2), (1, 3), (2, 7), (3, 6), (4, 5), (4, 7), (5, 6), (6, 7)] [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have terminal8_128Flag5 : usableFast 8 ([(1, 4), (1, 7), (2, 3), (2, 7), (3, 6), (4, 6), (5, 6), (5, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(1, 4), (1, 7), (2, 3), (2, 7), (3, 6), (4, 6), (5, 6), (5, 7)] [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have terminal8_128Flag6 : usableFast 8 ([(1, 2), (1, 3), (2, 7), (3, 6), (4, 6), (4, 7), (5, 6), (5, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(1, 2), (1, 3), (2, 7), (3, 6), (4, 6), (4, 7), (5, 6), (5, 7)] [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have terminal8_128Flag7 : usableFast 8 ([(1, 7), (2, 5), (2, 6), (3, 4), (3, 6), (4, 7), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(1, 7), (2, 5), (2, 6), (3, 4), (3, 6), (4, 7), (5, 7), (6, 7)] [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp [terminal8_128In, terminal8_128Out, terminal8_128Flag0, terminal8_128Flag1, terminal8_128Flag2, terminal8_128Flag3, terminal8_128Flag4, terminal8_128Flag5, terminal8_128Flag6, terminal8_128Flag7]
  rw [← checked]
  exact terminalCovers_filter terminal8_128In

def terminal8_136In : List (Labels 8) := [[(1, 5), (2, 5), (2, 7), (3, 5), (3, 6), (4, 6), (4, 7), (6, 7)], [(1, 5), (2, 3), (2, 6), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)], [(1, 7), (2, 3), (2, 4), (3, 6), (4, 7), (5, 6), (5, 7), (6, 7)], [(1, 5), (2, 3), (2, 4), (3, 7), (4, 6), (5, 6), (5, 7), (6, 7)], [(1, 5), (2, 3), (2, 7), (3, 6), (4, 6), (4, 7), (5, 6), (5, 7)], [(1, 2), (2, 7), (3, 4), (3, 6), (4, 7), (5, 6), (5, 7), (6, 7)], [(1, 2), (2, 5), (3, 4), (3, 7), (4, 6), (5, 6), (5, 7), (6, 7)], [(1, 5), (1, 6), (2, 3), (2, 4), (3, 7), (4, 7), (5, 7), (6, 7)]]
def terminal8_136Out : List (Labels 8) := []
theorem terminal8_136 : TerminalCovers 8 terminal8_136In terminal8_136Out := by
  have checked : terminal8_136In.filter (usableFast 8) = terminal8_136Out := by
    have terminal8_136Flag0 : usableFast 8 ([(1, 5), (2, 5), (2, 7), (3, 5), (3, 6), (4, 6), (4, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(1, 5), (2, 5), (2, 7), (3, 5), (3, 6), (4, 6), (4, 7), (6, 7)] [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have terminal8_136Flag1 : usableFast 8 ([(1, 5), (2, 3), (2, 6), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(1, 5), (2, 3), (2, 6), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)] [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have terminal8_136Flag2 : usableFast 8 ([(1, 7), (2, 3), (2, 4), (3, 6), (4, 7), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(1, 7), (2, 3), (2, 4), (3, 6), (4, 7), (5, 6), (5, 7), (6, 7)] [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have terminal8_136Flag3 : usableFast 8 ([(1, 5), (2, 3), (2, 4), (3, 7), (4, 6), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(1, 5), (2, 3), (2, 4), (3, 7), (4, 6), (5, 6), (5, 7), (6, 7)] [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have terminal8_136Flag4 : usableFast 8 ([(1, 5), (2, 3), (2, 7), (3, 6), (4, 6), (4, 7), (5, 6), (5, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(1, 5), (2, 3), (2, 7), (3, 6), (4, 6), (4, 7), (5, 6), (5, 7)] [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have terminal8_136Flag5 : usableFast 8 ([(1, 2), (2, 7), (3, 4), (3, 6), (4, 7), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(1, 2), (2, 7), (3, 4), (3, 6), (4, 7), (5, 6), (5, 7), (6, 7)] [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have terminal8_136Flag6 : usableFast 8 ([(1, 2), (2, 5), (3, 4), (3, 7), (4, 6), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(1, 2), (2, 5), (3, 4), (3, 7), (4, 6), (5, 6), (5, 7), (6, 7)] [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have terminal8_136Flag7 : usableFast 8 ([(1, 5), (1, 6), (2, 3), (2, 4), (3, 7), (4, 7), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(1, 5), (1, 6), (2, 3), (2, 4), (3, 7), (4, 7), (5, 7), (6, 7)] [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp [terminal8_136In, terminal8_136Out, terminal8_136Flag0, terminal8_136Flag1, terminal8_136Flag2, terminal8_136Flag3, terminal8_136Flag4, terminal8_136Flag5, terminal8_136Flag6, terminal8_136Flag7]
  rw [← checked]
  exact terminalCovers_filter terminal8_136In

end AndresRezan.ConnectedCensus.EightOrder8
