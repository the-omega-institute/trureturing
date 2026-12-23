/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderEight/EightOrder8Terminal8Part3
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderEight/EightOrder8Terminal8Part3
   mirror-E: none(waiver:deficit-eight-mathematical-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.paper_deficit_eight; instance=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderEight/EightOrder8Terminal8Part3.terminal8_72
   digest: The batch represents exactly the eligible graph isomorphism classes of its input. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderEight.EightOrder8Step0Part0
import D5.S3.Combinatorics.Graph.MatchedInvolution.CutCertificates
import D5.S3.Combinatorics.Graph.MatchedInvolution.TerminalChecks

namespace AndresRezan.ConnectedCensus.EightOrder8

def terminal8_72In : List (Labels 8) := [[(0, 6), (1, 7), (2, 7), (3, 4), (3, 5), (4, 6), (5, 7), (6, 7)], [(0, 3), (1, 5), (2, 5), (3, 6), (4, 6), (4, 7), (5, 7), (6, 7)], [(0, 3), (1, 7), (2, 7), (3, 6), (4, 5), (4, 6), (5, 7), (6, 7)], [(0, 3), (1, 7), (2, 7), (3, 4), (4, 6), (5, 6), (5, 7), (6, 7)], [(0, 2), (1, 2), (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)], [(0, 5), (1, 5), (2, 6), (3, 6), (3, 7), (4, 6), (4, 7), (5, 7)], [(0, 6), (1, 6), (2, 7), (3, 4), (3, 5), (4, 7), (5, 7), (6, 7)], [(0, 3), (1, 3), (2, 7), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)]]
def terminal8_72Out : List (Labels 8) := []
theorem terminal8_72 : TerminalCovers 8 terminal8_72In terminal8_72Out := by
  have checked : terminal8_72In.filter (usableFast 8) = terminal8_72Out := by
    have terminal8_72Flag0 : usableFast 8 ([(0, 6), (1, 7), (2, 7), (3, 4), (3, 5), (4, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_nonlocal [(0, 6), (1, 7), (2, 7), (3, 4), (3, 5), (4, 6), (5, 7), (6, 7)] (by decide +kernel) (by decide +kernel)
    have terminal8_72Flag1 : usableFast 8 ([(0, 3), (1, 5), (2, 5), (3, 6), (4, 6), (4, 7), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_nonlocal [(0, 3), (1, 5), (2, 5), (3, 6), (4, 6), (4, 7), (5, 7), (6, 7)] (by decide +kernel) (by decide +kernel)
    have terminal8_72Flag2 : usableFast 8 ([(0, 3), (1, 7), (2, 7), (3, 6), (4, 5), (4, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_nonlocal [(0, 3), (1, 7), (2, 7), (3, 6), (4, 5), (4, 6), (5, 7), (6, 7)] (by decide +kernel) (by decide +kernel)
    have terminal8_72Flag3 : usableFast 8 ([(0, 3), (1, 7), (2, 7), (3, 4), (4, 6), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_nonlocal [(0, 3), (1, 7), (2, 7), (3, 4), (4, 6), (5, 6), (5, 7), (6, 7)] (by decide +kernel) (by decide +kernel)
    have terminal8_72Flag4 : usableFast 8 ([(0, 2), (1, 2), (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(0, 2), (1, 2), (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)] [0, 1, 2] 0 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have terminal8_72Flag5 : usableFast 8 ([(0, 5), (1, 5), (2, 6), (3, 6), (3, 7), (4, 6), (4, 7), (5, 7)] : Labels 8) = false := by
      exact unusable_of_nonlocal [(0, 5), (1, 5), (2, 6), (3, 6), (3, 7), (4, 6), (4, 7), (5, 7)] (by decide +kernel) (by decide +kernel)
    have terminal8_72Flag6 : usableFast 8 ([(0, 6), (1, 6), (2, 7), (3, 4), (3, 5), (4, 7), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_nonlocal [(0, 6), (1, 6), (2, 7), (3, 4), (3, 5), (4, 7), (5, 7), (6, 7)] (by decide +kernel) (by decide +kernel)
    have terminal8_72Flag7 : usableFast 8 ([(0, 3), (1, 3), (2, 7), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(0, 3), (1, 3), (2, 7), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)] [0, 1, 3] 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp [terminal8_72In, terminal8_72Out, terminal8_72Flag0, terminal8_72Flag1, terminal8_72Flag2, terminal8_72Flag3, terminal8_72Flag4, terminal8_72Flag5, terminal8_72Flag6, terminal8_72Flag7]
  rw [← checked]
  exact terminalCovers_filter terminal8_72In

def terminal8_80In : List (Labels 8) := [[(0, 3), (1, 3), (2, 5), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)], [(0, 2), (1, 2), (3, 6), (3, 7), (4, 5), (4, 7), (5, 7), (6, 7)], [(0, 5), (1, 5), (2, 6), (3, 4), (3, 7), (4, 7), (5, 6), (6, 7)], [(0, 3), (1, 6), (2, 6), (3, 7), (4, 5), (4, 7), (5, 7), (6, 7)], [(0, 6), (1, 5), (2, 7), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)], [(0, 5), (1, 5), (2, 6), (3, 7), (4, 6), (4, 7), (5, 7), (6, 7)], [(0, 4), (1, 5), (2, 7), (3, 7), (4, 6), (5, 6), (5, 7), (6, 7)], [(0, 4), (1, 4), (2, 6), (3, 5), (4, 7), (5, 6), (5, 7), (6, 7)]]
def terminal8_80Out : List (Labels 8) := [[(0, 6), (1, 5), (2, 7), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)]]
theorem terminal8_80 : TerminalCovers 8 terminal8_80In terminal8_80Out := by
  have checked : terminal8_80In.filter (usableFast 8) = terminal8_80Out := by
    have terminal8_80Flag0 : usableFast 8 ([(0, 3), (1, 3), (2, 5), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(0, 3), (1, 3), (2, 5), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)] [0, 1, 3] 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have terminal8_80Flag1 : usableFast 8 ([(0, 2), (1, 2), (3, 6), (3, 7), (4, 5), (4, 7), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(0, 2), (1, 2), (3, 6), (3, 7), (4, 5), (4, 7), (5, 7), (6, 7)] [0, 1, 2] 0 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have terminal8_80Flag2 : usableFast 8 ([(0, 5), (1, 5), (2, 6), (3, 4), (3, 7), (4, 7), (5, 6), (6, 7)] : Labels 8) = false := by
      exact unusable_of_nonlocal [(0, 5), (1, 5), (2, 6), (3, 4), (3, 7), (4, 7), (5, 6), (6, 7)] (by decide +kernel) (by decide +kernel)
    have terminal8_80Flag3 : usableFast 8 ([(0, 3), (1, 6), (2, 6), (3, 7), (4, 5), (4, 7), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_nonlocal [(0, 3), (1, 6), (2, 6), (3, 7), (4, 5), (4, 7), (5, 7), (6, 7)] (by decide +kernel) (by decide +kernel)
    have terminal8_80Flag4 : usableFast 8 ([(0, 6), (1, 5), (2, 7), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)] : Labels 8) = true := by
      exact usableFast_of_witness [(0, 6), (1, 5), (2, 7), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)] [1, 0, 3, 2, 4, 6, 5, 7] (by decide +kernel) (by decide +kernel)
    have terminal8_80Flag5 : usableFast 8 ([(0, 5), (1, 5), (2, 6), (3, 7), (4, 6), (4, 7), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_nonlocal [(0, 5), (1, 5), (2, 6), (3, 7), (4, 6), (4, 7), (5, 7), (6, 7)] (by decide +kernel) (by decide +kernel)
    have terminal8_80Flag6 : usableFast 8 ([(0, 4), (1, 5), (2, 7), (3, 7), (4, 6), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_nonlocal [(0, 4), (1, 5), (2, 7), (3, 7), (4, 6), (5, 6), (5, 7), (6, 7)] (by decide +kernel) (by decide +kernel)
    have terminal8_80Flag7 : usableFast 8 ([(0, 4), (1, 4), (2, 6), (3, 5), (4, 7), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_nonlocal [(0, 4), (1, 4), (2, 6), (3, 5), (4, 7), (5, 6), (5, 7), (6, 7)] (by decide +kernel) (by decide +kernel)
    simp [terminal8_80In, terminal8_80Out, terminal8_80Flag0, terminal8_80Flag1, terminal8_80Flag2, terminal8_80Flag3, terminal8_80Flag4, terminal8_80Flag5, terminal8_80Flag6, terminal8_80Flag7]
  rw [← checked]
  exact terminalCovers_filter terminal8_80In

def terminal8_88In : List (Labels 8) := [[(0, 7), (1, 7), (2, 3), (2, 4), (3, 4), (5, 6), (5, 7), (6, 7)], [(0, 3), (1, 7), (2, 7), (3, 7), (4, 5), (4, 6), (5, 6), (6, 7)], [(0, 3), (1, 7), (2, 7), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)], [(0, 6), (1, 7), (2, 7), (3, 4), (3, 6), (4, 7), (5, 6), (5, 7)], [(0, 3), (1, 7), (2, 7), (3, 4), (4, 7), (5, 6), (5, 7), (6, 7)], [(0, 3), (1, 6), (2, 7), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)], [(0, 5), (1, 6), (2, 7), (3, 7), (4, 5), (4, 7), (5, 6), (6, 7)], [(0, 4), (1, 6), (2, 7), (3, 7), (4, 7), (5, 6), (5, 7), (6, 7)]]
def terminal8_88Out : List (Labels 8) := []
theorem terminal8_88 : TerminalCovers 8 terminal8_88In terminal8_88Out := by
  have checked : terminal8_88In.filter (usableFast 8) = terminal8_88Out := by
    have terminal8_88Flag0 : usableFast 8 ([(0, 7), (1, 7), (2, 3), (2, 4), (3, 4), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(0, 7), (1, 7), (2, 3), (2, 4), (3, 4), (5, 6), (5, 7), (6, 7)] [0, 1, 5, 6, 7] 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have terminal8_88Flag1 : usableFast 8 ([(0, 3), (1, 7), (2, 7), (3, 7), (4, 5), (4, 6), (5, 6), (6, 7)] : Labels 8) = false := by
      exact unusable_of_nonlocal [(0, 3), (1, 7), (2, 7), (3, 7), (4, 5), (4, 6), (5, 6), (6, 7)] (by decide +kernel) (by decide +kernel)
    have terminal8_88Flag2 : usableFast 8 ([(0, 3), (1, 7), (2, 7), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_nonlocal [(0, 3), (1, 7), (2, 7), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)] (by decide +kernel) (by decide +kernel)
    have terminal8_88Flag3 : usableFast 8 ([(0, 6), (1, 7), (2, 7), (3, 4), (3, 6), (4, 7), (5, 6), (5, 7)] : Labels 8) = false := by
      exact unusable_of_nonlocal [(0, 6), (1, 7), (2, 7), (3, 4), (3, 6), (4, 7), (5, 6), (5, 7)] (by decide +kernel) (by decide +kernel)
    have terminal8_88Flag4 : usableFast 8 ([(0, 3), (1, 7), (2, 7), (3, 4), (4, 7), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_nonlocal [(0, 3), (1, 7), (2, 7), (3, 4), (4, 7), (5, 6), (5, 7), (6, 7)] (by decide +kernel) (by decide +kernel)
    have terminal8_88Flag5 : usableFast 8 ([(0, 3), (1, 6), (2, 7), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)] : Labels 8) = false := by
      exact unusable_of_nonlocal [(0, 3), (1, 6), (2, 7), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)] (by decide +kernel) (by decide +kernel)
    have terminal8_88Flag6 : usableFast 8 ([(0, 5), (1, 6), (2, 7), (3, 7), (4, 5), (4, 7), (5, 6), (6, 7)] : Labels 8) = false := by
      exact unusable_of_nonlocal [(0, 5), (1, 6), (2, 7), (3, 7), (4, 5), (4, 7), (5, 6), (6, 7)] (by decide +kernel) (by decide +kernel)
    have terminal8_88Flag7 : usableFast 8 ([(0, 4), (1, 6), (2, 7), (3, 7), (4, 7), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_nonlocal [(0, 4), (1, 6), (2, 7), (3, 7), (4, 7), (5, 6), (5, 7), (6, 7)] (by decide +kernel) (by decide +kernel)
    simp [terminal8_88In, terminal8_88Out, terminal8_88Flag0, terminal8_88Flag1, terminal8_88Flag2, terminal8_88Flag3, terminal8_88Flag4, terminal8_88Flag5, terminal8_88Flag6, terminal8_88Flag7]
  rw [← checked]
  exact terminalCovers_filter terminal8_88In

end AndresRezan.ConnectedCensus.EightOrder8
