/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderEight/EightOrder8Terminal8Part7
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderEight/EightOrder8Terminal8Part7
   mirror-E: none(waiver:deficit-eight-mathematical-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.paper_deficit_eight; instance=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderEight/EightOrder8Terminal8Part7.terminal8_168
   digest: The batch represents exactly the eligible graph isomorphism classes of its input. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderEight.EightOrder8Step0Part0
import D5.S3.Combinatorics.Graph.MatchedInvolution.CutCertificates
import D5.S3.Combinatorics.Graph.MatchedInvolution.TerminalChecks

namespace AndresRezan.ConnectedCensus.EightOrder8

def terminal8_168In : List (Labels 8) := [[(1, 7), (2, 7), (3, 5), (3, 6), (4, 5), (4, 6), (5, 7), (6, 7)], [(1, 5), (2, 5), (3, 6), (3, 7), (4, 6), (4, 7), (5, 7), (6, 7)], [(1, 4), (2, 4), (3, 5), (3, 6), (4, 7), (5, 6), (5, 7), (6, 7)], [(1, 7), (2, 7), (3, 4), (3, 6), (4, 5), (5, 6), (5, 7), (6, 7)], [(1, 3), (2, 3), (4, 5), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)], [(1, 7), (2, 7), (3, 5), (3, 6), (4, 5), (4, 7), (5, 6), (6, 7)], [(1, 6), (2, 6), (3, 4), (3, 7), (4, 7), (5, 6), (5, 7), (6, 7)], [(1, 7), (2, 7), (3, 4), (3, 6), (4, 7), (5, 6), (5, 7), (6, 7)]]
def terminal8_168Out : List (Labels 8) := []
theorem terminal8_168 : TerminalCovers 8 terminal8_168In terminal8_168Out := by
  have checked : terminal8_168In.filter (usableFast 8) = terminal8_168Out := by
    have terminal8_168Flag0 : usableFast 8 ([(1, 7), (2, 7), (3, 5), (3, 6), (4, 5), (4, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(1, 7), (2, 7), (3, 5), (3, 6), (4, 5), (4, 6), (5, 7), (6, 7)] [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have terminal8_168Flag1 : usableFast 8 ([(1, 5), (2, 5), (3, 6), (3, 7), (4, 6), (4, 7), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(1, 5), (2, 5), (3, 6), (3, 7), (4, 6), (4, 7), (5, 7), (6, 7)] [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have terminal8_168Flag2 : usableFast 8 ([(1, 4), (2, 4), (3, 5), (3, 6), (4, 7), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(1, 4), (2, 4), (3, 5), (3, 6), (4, 7), (5, 6), (5, 7), (6, 7)] [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have terminal8_168Flag3 : usableFast 8 ([(1, 7), (2, 7), (3, 4), (3, 6), (4, 5), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(1, 7), (2, 7), (3, 4), (3, 6), (4, 5), (5, 6), (5, 7), (6, 7)] [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have terminal8_168Flag4 : usableFast 8 ([(1, 3), (2, 3), (4, 5), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(1, 3), (2, 3), (4, 5), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)] [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have terminal8_168Flag5 : usableFast 8 ([(1, 7), (2, 7), (3, 5), (3, 6), (4, 5), (4, 7), (5, 6), (6, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(1, 7), (2, 7), (3, 5), (3, 6), (4, 5), (4, 7), (5, 6), (6, 7)] [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have terminal8_168Flag6 : usableFast 8 ([(1, 6), (2, 6), (3, 4), (3, 7), (4, 7), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(1, 6), (2, 6), (3, 4), (3, 7), (4, 7), (5, 6), (5, 7), (6, 7)] [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have terminal8_168Flag7 : usableFast 8 ([(1, 7), (2, 7), (3, 4), (3, 6), (4, 7), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(1, 7), (2, 7), (3, 4), (3, 6), (4, 7), (5, 6), (5, 7), (6, 7)] [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp [terminal8_168In, terminal8_168Out, terminal8_168Flag0, terminal8_168Flag1, terminal8_168Flag2, terminal8_168Flag3, terminal8_168Flag4, terminal8_168Flag5, terminal8_168Flag6, terminal8_168Flag7]
  rw [← checked]
  exact terminalCovers_filter terminal8_168In

def terminal8_176In : List (Labels 8) := [[(1, 4), (2, 7), (3, 7), (4, 5), (4, 6), (5, 6), (5, 7), (6, 7)], [(1, 6), (2, 6), (3, 7), (4, 5), (4, 7), (5, 6), (5, 7), (6, 7)], [(1, 5), (2, 7), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)], [(1, 2), (2, 7), (3, 6), (3, 7), (4, 5), (4, 7), (5, 7), (6, 7)], [(1, 2), (3, 4), (3, 5), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)], [(1, 2), (3, 6), (3, 7), (4, 5), (4, 7), (5, 6), (5, 7), (6, 7)], [(1, 2), (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)], [(1, 2), (3, 7), (4, 5), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)]]
def terminal8_176Out : List (Labels 8) := []
theorem terminal8_176 : TerminalCovers 8 terminal8_176In terminal8_176Out := by
  have checked : terminal8_176In.filter (usableFast 8) = terminal8_176Out := by
    have terminal8_176Flag0 : usableFast 8 ([(1, 4), (2, 7), (3, 7), (4, 5), (4, 6), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(1, 4), (2, 7), (3, 7), (4, 5), (4, 6), (5, 6), (5, 7), (6, 7)] [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have terminal8_176Flag1 : usableFast 8 ([(1, 6), (2, 6), (3, 7), (4, 5), (4, 7), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(1, 6), (2, 6), (3, 7), (4, 5), (4, 7), (5, 6), (5, 7), (6, 7)] [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have terminal8_176Flag2 : usableFast 8 ([(1, 5), (2, 7), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(1, 5), (2, 7), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)] [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have terminal8_176Flag3 : usableFast 8 ([(1, 2), (2, 7), (3, 6), (3, 7), (4, 5), (4, 7), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(1, 2), (2, 7), (3, 6), (3, 7), (4, 5), (4, 7), (5, 7), (6, 7)] [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have terminal8_176Flag4 : usableFast 8 ([(1, 2), (3, 4), (3, 5), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(1, 2), (3, 4), (3, 5), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)] [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have terminal8_176Flag5 : usableFast 8 ([(1, 2), (3, 6), (3, 7), (4, 5), (4, 7), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(1, 2), (3, 6), (3, 7), (4, 5), (4, 7), (5, 6), (5, 7), (6, 7)] [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have terminal8_176Flag6 : usableFast 8 ([(1, 2), (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(1, 2), (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)] [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have terminal8_176Flag7 : usableFast 8 ([(1, 2), (3, 7), (4, 5), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(1, 2), (3, 7), (4, 5), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)] [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp [terminal8_176In, terminal8_176Out, terminal8_176Flag0, terminal8_176Flag1, terminal8_176Flag2, terminal8_176Flag3, terminal8_176Flag4, terminal8_176Flag5, terminal8_176Flag6, terminal8_176Flag7]
  rw [← checked]
  exact terminalCovers_filter terminal8_176In

def terminal8_184In : List (Labels 8) := [[(1, 7), (2, 7), (3, 6), (3, 7), (4, 5), (4, 7), (5, 7), (6, 7)], [(2, 4), (2, 6), (3, 4), (3, 5), (4, 7), (5, 6), (5, 7), (6, 7)], [(2, 5), (2, 6), (3, 6), (3, 7), (4, 5), (4, 7), (5, 7), (6, 7)], [(2, 5), (2, 7), (3, 4), (3, 6), (4, 6), (4, 7), (5, 6), (5, 7)], [(2, 3), (2, 5), (3, 4), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)], [(2, 3), (2, 5), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)], [(2, 6), (2, 7), (3, 4), (3, 5), (4, 6), (4, 7), (5, 6), (5, 7)], [(2, 5), (2, 7), (3, 5), (3, 7), (4, 6), (4, 7), (5, 6), (6, 7)]]
def terminal8_184Out : List (Labels 8) := []
theorem terminal8_184 : TerminalCovers 8 terminal8_184In terminal8_184Out := by
  have checked : terminal8_184In.filter (usableFast 8) = terminal8_184Out := by
    have terminal8_184Flag0 : usableFast 8 ([(1, 7), (2, 7), (3, 6), (3, 7), (4, 5), (4, 7), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(1, 7), (2, 7), (3, 6), (3, 7), (4, 5), (4, 7), (5, 7), (6, 7)] [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have terminal8_184Flag1 : usableFast 8 ([(2, 4), (2, 6), (3, 4), (3, 5), (4, 7), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(2, 4), (2, 6), (3, 4), (3, 5), (4, 7), (5, 6), (5, 7), (6, 7)] [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have terminal8_184Flag2 : usableFast 8 ([(2, 5), (2, 6), (3, 6), (3, 7), (4, 5), (4, 7), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(2, 5), (2, 6), (3, 6), (3, 7), (4, 5), (4, 7), (5, 7), (6, 7)] [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have terminal8_184Flag3 : usableFast 8 ([(2, 5), (2, 7), (3, 4), (3, 6), (4, 6), (4, 7), (5, 6), (5, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(2, 5), (2, 7), (3, 4), (3, 6), (4, 6), (4, 7), (5, 6), (5, 7)] [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have terminal8_184Flag4 : usableFast 8 ([(2, 3), (2, 5), (3, 4), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(2, 3), (2, 5), (3, 4), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)] [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have terminal8_184Flag5 : usableFast 8 ([(2, 3), (2, 5), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(2, 3), (2, 5), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)] [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have terminal8_184Flag6 : usableFast 8 ([(2, 6), (2, 7), (3, 4), (3, 5), (4, 6), (4, 7), (5, 6), (5, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(2, 6), (2, 7), (3, 4), (3, 5), (4, 6), (4, 7), (5, 6), (5, 7)] [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have terminal8_184Flag7 : usableFast 8 ([(2, 5), (2, 7), (3, 5), (3, 7), (4, 6), (4, 7), (5, 6), (6, 7)] : Labels 8) = false := by
      exact unusable_of_cut [(2, 5), (2, 7), (3, 5), (3, 7), (4, 6), (4, 7), (5, 6), (6, 7)] [0] 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp [terminal8_184In, terminal8_184Out, terminal8_184Flag0, terminal8_184Flag1, terminal8_184Flag2, terminal8_184Flag3, terminal8_184Flag4, terminal8_184Flag5, terminal8_184Flag6, terminal8_184Flag7]
  rw [← checked]
  exact terminalCovers_filter terminal8_184In

end AndresRezan.ConnectedCensus.EightOrder8
