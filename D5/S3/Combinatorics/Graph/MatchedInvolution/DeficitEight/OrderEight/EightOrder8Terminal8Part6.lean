/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderEight/EightOrder8Terminal8Part6
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderEight/EightOrder8Terminal8Part6
   mirror-E: none(waiver:deficit-eight-mathematical-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.paper_deficit_eight; instance=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderEight/EightOrder8Terminal8Part6.terminal8_144
   digest: The batch represents exactly the eligible graph isomorphism classes of its input. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderEight.EightOrder8Step0Part0
import D5.S3.Combinatorics.Graph.MatchedInvolution.CutCertificates
import D5.S3.Combinatorics.Graph.MatchedInvolution.TerminalChecks

namespace AndresRezan.ConnectedCensus.EightOrder8

def terminal8_144In : List (Labels 8) := [[(1, 5), (2, 5), (2, 6), (3, 6), (3, 7), (4, 6), (4, 7), (5, 7)], [(1, 6), (2, 3), (2, 4), (3, 7), (4, 7), (5, 6), (5, 7), (6, 7)], [(1, 2), (2, 7), (3, 5), (3, 6), (4, 5), (4, 6), (5, 7), (6, 7)], [(1, 2), (2, 3), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)], [(1, 5), (2, 7), (3, 5), (3, 6), (4, 6), (4, 7), (5, 7), (6, 7)], [(1, 5), (2, 7), (3, 4), (3, 6), (4, 7), (5, 6), (5, 7), (6, 7)], [(1, 5), (2, 4), (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)], [(1, 4), (2, 5), (3, 4), (3, 6), (4, 7), (5, 6), (5, 7), (6, 7)]]
def terminal8_144Out : List (Labels 8) := []
theorem terminal8_144 : TerminalCovers 8 terminal8_144In terminal8_144Out := by
  have checked : terminal8_144In.filter (usableFast 8) = terminal8_144Out := by
    have terminal8_144Flag0 : usableFast 8 ([(1, 5), (2, 5), (2, 6), (3, 6), (3, 7), (4, 6), (4, 7), (5, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(1, 5), (2, 5), (2, 6), (3, 6), (3, 7), (4, 6), (4, 7), (5, 7)] [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have terminal8_144Flag1 : usableFast 8 ([(1, 6), (2, 3), (2, 4), (3, 7), (4, 7), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(1, 6), (2, 3), (2, 4), (3, 7), (4, 7), (5, 6), (5, 7), (6, 7)] [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have terminal8_144Flag2 : usableFast 8 ([(1, 2), (2, 7), (3, 5), (3, 6), (4, 5), (4, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(1, 2), (2, 7), (3, 5), (3, 6), (4, 5), (4, 6), (5, 7), (6, 7)] [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have terminal8_144Flag3 : usableFast 8 ([(1, 2), (2, 3), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(1, 2), (2, 3), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)] [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have terminal8_144Flag4 : usableFast 8 ([(1, 5), (2, 7), (3, 5), (3, 6), (4, 6), (4, 7), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(1, 5), (2, 7), (3, 5), (3, 6), (4, 6), (4, 7), (5, 7), (6, 7)] [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have terminal8_144Flag5 : usableFast 8 ([(1, 5), (2, 7), (3, 4), (3, 6), (4, 7), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(1, 5), (2, 7), (3, 4), (3, 6), (4, 7), (5, 6), (5, 7), (6, 7)] [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have terminal8_144Flag6 : usableFast 8 ([(1, 5), (2, 4), (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(1, 5), (2, 4), (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)] [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have terminal8_144Flag7 : usableFast 8 ([(1, 4), (2, 5), (3, 4), (3, 6), (4, 7), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(1, 4), (2, 5), (3, 4), (3, 6), (4, 7), (5, 6), (5, 7), (6, 7)] [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp [terminal8_144In, terminal8_144Out, terminal8_144Flag0, terminal8_144Flag1, terminal8_144Flag2, terminal8_144Flag3, terminal8_144Flag4, terminal8_144Flag5, terminal8_144Flag6, terminal8_144Flag7]
  rw [← checked]
  exact terminalCovers_filter terminal8_144In

def terminal8_152In : List (Labels 8) := [[(1, 3), (2, 5), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)], [(1, 3), (2, 7), (3, 5), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)], [(1, 6), (2, 5), (3, 6), (3, 7), (4, 5), (4, 7), (5, 7), (6, 7)], [(1, 3), (2, 4), (3, 5), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)], [(1, 7), (2, 3), (2, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)], [(1, 7), (2, 3), (2, 4), (3, 7), (4, 7), (5, 6), (5, 7), (6, 7)], [(1, 2), (2, 7), (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)], [(1, 5), (2, 7), (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)]]
def terminal8_152Out : List (Labels 8) := []
theorem terminal8_152 : TerminalCovers 8 terminal8_152In terminal8_152Out := by
  have checked : terminal8_152In.filter (usableFast 8) = terminal8_152Out := by
    have terminal8_152Flag0 : usableFast 8 ([(1, 3), (2, 5), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(1, 3), (2, 5), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)] [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have terminal8_152Flag1 : usableFast 8 ([(1, 3), (2, 7), (3, 5), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(1, 3), (2, 7), (3, 5), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)] [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have terminal8_152Flag2 : usableFast 8 ([(1, 6), (2, 5), (3, 6), (3, 7), (4, 5), (4, 7), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(1, 6), (2, 5), (3, 6), (3, 7), (4, 5), (4, 7), (5, 7), (6, 7)] [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have terminal8_152Flag3 : usableFast 8 ([(1, 3), (2, 4), (3, 5), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(1, 3), (2, 4), (3, 5), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)] [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have terminal8_152Flag4 : usableFast 8 ([(1, 7), (2, 3), (2, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(1, 7), (2, 3), (2, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)] [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have terminal8_152Flag5 : usableFast 8 ([(1, 7), (2, 3), (2, 4), (3, 7), (4, 7), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(1, 7), (2, 3), (2, 4), (3, 7), (4, 7), (5, 6), (5, 7), (6, 7)] [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have terminal8_152Flag6 : usableFast 8 ([(1, 2), (2, 7), (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(1, 2), (2, 7), (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)] [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have terminal8_152Flag7 : usableFast 8 ([(1, 5), (2, 7), (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(1, 5), (2, 7), (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)] [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp [terminal8_152In, terminal8_152Out, terminal8_152Flag0, terminal8_152Flag1, terminal8_152Flag2, terminal8_152Flag3, terminal8_152Flag4, terminal8_152Flag5, terminal8_152Flag6, terminal8_152Flag7]
  rw [← checked]
  exact terminalCovers_filter terminal8_152In

def terminal8_160In : List (Labels 8) := [[(1, 3), (2, 7), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)], [(1, 5), (2, 7), (3, 5), (3, 7), (4, 6), (4, 7), (5, 6), (6, 7)], [(1, 7), (2, 6), (3, 4), (3, 7), (4, 6), (5, 6), (5, 7), (6, 7)], [(1, 6), (2, 3), (2, 7), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)], [(1, 6), (2, 7), (3, 4), (3, 7), (4, 7), (5, 6), (5, 7), (6, 7)], [(1, 3), (2, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)], [(1, 5), (2, 4), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)], [(1, 5), (2, 7), (3, 6), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)]]
def terminal8_160Out : List (Labels 8) := []
theorem terminal8_160 : TerminalCovers 8 terminal8_160In terminal8_160Out := by
  have checked : terminal8_160In.filter (usableFast 8) = terminal8_160Out := by
    have terminal8_160Flag0 : usableFast 8 ([(1, 3), (2, 7), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(1, 3), (2, 7), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)] [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have terminal8_160Flag1 : usableFast 8 ([(1, 5), (2, 7), (3, 5), (3, 7), (4, 6), (4, 7), (5, 6), (6, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(1, 5), (2, 7), (3, 5), (3, 7), (4, 6), (4, 7), (5, 6), (6, 7)] [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have terminal8_160Flag2 : usableFast 8 ([(1, 7), (2, 6), (3, 4), (3, 7), (4, 6), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(1, 7), (2, 6), (3, 4), (3, 7), (4, 6), (5, 6), (5, 7), (6, 7)] [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have terminal8_160Flag3 : usableFast 8 ([(1, 6), (2, 3), (2, 7), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(1, 6), (2, 3), (2, 7), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)] [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have terminal8_160Flag4 : usableFast 8 ([(1, 6), (2, 7), (3, 4), (3, 7), (4, 7), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(1, 6), (2, 7), (3, 4), (3, 7), (4, 7), (5, 6), (5, 7), (6, 7)] [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have terminal8_160Flag5 : usableFast 8 ([(1, 3), (2, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(1, 3), (2, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)] [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have terminal8_160Flag6 : usableFast 8 ([(1, 5), (2, 4), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(1, 5), (2, 4), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)] [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have terminal8_160Flag7 : usableFast 8 ([(1, 5), (2, 7), (3, 6), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(1, 5), (2, 7), (3, 6), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)] [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp [terminal8_160In, terminal8_160Out, terminal8_160Flag0, terminal8_160Flag1, terminal8_160Flag2, terminal8_160Flag3, terminal8_160Flag4, terminal8_160Flag5, terminal8_160Flag6, terminal8_160Flag7]
  rw [← checked]
  exact terminalCovers_filter terminal8_160In

end AndresRezan.ConnectedCensus.EightOrder8
