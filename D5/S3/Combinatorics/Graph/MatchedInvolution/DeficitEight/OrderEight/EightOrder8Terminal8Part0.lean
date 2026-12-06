/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderEight/EightOrder8Terminal8Part0
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderEight/EightOrder8Terminal8Part0
   mirror-E: none(waiver:deficit-eight-mathematical-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.paper_deficit_eight; instance=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderEight/EightOrder8Terminal8Part0.terminal8_0
   digest: The batch represents exactly the eligible graph isomorphism classes of its input. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderEight.EightOrder8Step0Part0
import D5.S3.Combinatorics.Graph.MatchedInvolution.WitnessTables
import D5.S3.Combinatorics.Graph.MatchedInvolution.TerminalChecks

namespace AndresRezan.ConnectedCensus.EightOrder8

def terminal8_0In : List (Labels 8) := [[(0, 6), (0, 7), (1, 5), (1, 7), (2, 4), (2, 6), (3, 4), (3, 5)], [(0, 7), (1, 2), (1, 4), (2, 3), (3, 6), (4, 5), (5, 7), (6, 7)], [(0, 1), (1, 2), (2, 3), (3, 4), (4, 7), (5, 6), (5, 7), (6, 7)], [(0, 1), (1, 7), (2, 3), (2, 4), (3, 6), (4, 5), (5, 7), (6, 7)], [(0, 1), (1, 4), (2, 3), (2, 6), (3, 5), (4, 7), (5, 7), (6, 7)], [(0, 1), (1, 2), (2, 4), (3, 5), (3, 6), (4, 7), (5, 7), (6, 7)], [(0, 7), (1, 6), (2, 3), (2, 5), (3, 4), (4, 7), (5, 6), (6, 7)], [(0, 2), (1, 6), (2, 7), (3, 4), (3, 5), (4, 6), (5, 7), (6, 7)]]
def terminal8_0Out : List (Labels 8) := [[(0, 6), (0, 7), (1, 5), (1, 7), (2, 4), (2, 6), (3, 4), (3, 5)]]
set_option maxHeartbeats 1400000 in
theorem terminal8_0 : TerminalCovers 8 terminal8_0In terminal8_0Out := by
  have checked : terminal8_0In.filter (usableFast 8) = terminal8_0Out := by
    have terminal8_0Flag0 : usableFast 8 ([(0, 6), (0, 7), (1, 5), (1, 7), (2, 4), (2, 6), (3, 4), (3, 5)] : Labels 8) = true := by
      exact usableFast_of_witness [(0, 6), (0, 7), (1, 5), (1, 7), (2, 4), (2, 6), (3, 4), (3, 5)] [0, 2, 1, 3, 5, 4, 7, 6] (by decide +kernel) (by decide +kernel)
    have terminal8_0Flag1 : usableFast 8 ([(0, 7), (1, 2), (1, 4), (2, 3), (3, 6), (4, 5), (5, 7), (6, 7)] : Labels 8) = false := by
      first
      | exact unusable_of_nonlocal ([(0, 7), (1, 2), (1, 4), (2, 3), (3, 6), (4, 5), (5, 7), (6, 7)] : Labels 8) (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
      | decide +kernel
    have terminal8_0Flag2 : usableFast 8 ([(0, 1), (1, 2), (2, 3), (3, 4), (4, 7), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      first
      | exact unusable_of_nonlocal ([(0, 1), (1, 2), (2, 3), (3, 4), (4, 7), (5, 6), (5, 7), (6, 7)] : Labels 8) (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
      | decide +kernel
    have terminal8_0Flag3 : usableFast 8 ([(0, 1), (1, 7), (2, 3), (2, 4), (3, 6), (4, 5), (5, 7), (6, 7)] : Labels 8) = false := by
      first
      | exact unusable_of_nonlocal ([(0, 1), (1, 7), (2, 3), (2, 4), (3, 6), (4, 5), (5, 7), (6, 7)] : Labels 8) (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
      | decide +kernel
    have terminal8_0Flag4 : usableFast 8 ([(0, 1), (1, 4), (2, 3), (2, 6), (3, 5), (4, 7), (5, 7), (6, 7)] : Labels 8) = false := by
      first
      | exact unusable_of_nonlocal ([(0, 1), (1, 4), (2, 3), (2, 6), (3, 5), (4, 7), (5, 7), (6, 7)] : Labels 8) (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
      | decide +kernel
    have terminal8_0Flag5 : usableFast 8 ([(0, 1), (1, 2), (2, 4), (3, 5), (3, 6), (4, 7), (5, 7), (6, 7)] : Labels 8) = false := by
      first
      | exact unusable_of_nonlocal ([(0, 1), (1, 2), (2, 4), (3, 5), (3, 6), (4, 7), (5, 7), (6, 7)] : Labels 8) (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
      | decide +kernel
    have terminal8_0Flag6 : usableFast 8 ([(0, 7), (1, 6), (2, 3), (2, 5), (3, 4), (4, 7), (5, 6), (6, 7)] : Labels 8) = false := by
      first
      | exact unusable_of_nonlocal ([(0, 7), (1, 6), (2, 3), (2, 5), (3, 4), (4, 7), (5, 6), (6, 7)] : Labels 8) (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
      | decide +kernel
    have terminal8_0Flag7 : usableFast 8 ([(0, 2), (1, 6), (2, 7), (3, 4), (3, 5), (4, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      first
      | exact unusable_of_nonlocal ([(0, 2), (1, 6), (2, 7), (3, 4), (3, 5), (4, 6), (5, 7), (6, 7)] : Labels 8) (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
      | decide +kernel
    simp [terminal8_0In, terminal8_0Out, terminal8_0Flag0, terminal8_0Flag1, terminal8_0Flag2, terminal8_0Flag3, terminal8_0Flag4, terminal8_0Flag5, terminal8_0Flag6, terminal8_0Flag7]
  rw [← checked]
  exact terminalCovers_filter terminal8_0In

def terminal8_8In : List (Labels 8) := [[(0, 2), (1, 6), (2, 3), (3, 4), (4, 7), (5, 6), (5, 7), (6, 7)], [(0, 2), (1, 6), (2, 3), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)], [(0, 3), (1, 2), (2, 7), (3, 6), (4, 5), (4, 7), (5, 6), (6, 7)], [(0, 2), (1, 3), (2, 4), (3, 6), (4, 7), (5, 6), (5, 7), (6, 7)], [(0, 6), (0, 7), (1, 6), (1, 7), (2, 4), (2, 5), (3, 4), (3, 5)], [(0, 7), (1, 3), (1, 4), (2, 3), (2, 4), (5, 6), (5, 7), (6, 7)], [(0, 2), (1, 6), (2, 6), (3, 4), (3, 5), (4, 7), (5, 7), (6, 7)], [(0, 3), (1, 2), (2, 3), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)]]
def terminal8_8Out : List (Labels 8) := []
set_option maxHeartbeats 1400000 in
theorem terminal8_8 : TerminalCovers 8 terminal8_8In terminal8_8Out := by
  have checked : terminal8_8In.filter (usableFast 8) = terminal8_8Out := by
    have terminal8_8Flag0 : usableFast 8 ([(0, 2), (1, 6), (2, 3), (3, 4), (4, 7), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      first
      | exact unusable_of_nonlocal ([(0, 2), (1, 6), (2, 3), (3, 4), (4, 7), (5, 6), (5, 7), (6, 7)] : Labels 8) (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
      | decide +kernel
    have terminal8_8Flag1 : usableFast 8 ([(0, 2), (1, 6), (2, 3), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      first
      | exact unusable_of_nonlocal ([(0, 2), (1, 6), (2, 3), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)] : Labels 8) (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
      | decide +kernel
    have terminal8_8Flag2 : usableFast 8 ([(0, 3), (1, 2), (2, 7), (3, 6), (4, 5), (4, 7), (5, 6), (6, 7)] : Labels 8) = false := by
      first
      | exact unusable_of_nonlocal ([(0, 3), (1, 2), (2, 7), (3, 6), (4, 5), (4, 7), (5, 6), (6, 7)] : Labels 8) (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
      | decide +kernel
    have terminal8_8Flag3 : usableFast 8 ([(0, 2), (1, 3), (2, 4), (3, 6), (4, 7), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      first
      | exact unusable_of_nonlocal ([(0, 2), (1, 3), (2, 4), (3, 6), (4, 7), (5, 6), (5, 7), (6, 7)] : Labels 8) (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
      | decide +kernel
    have terminal8_8Flag4 : usableFast 8 ([(0, 6), (0, 7), (1, 6), (1, 7), (2, 4), (2, 5), (3, 4), (3, 5)] : Labels 8) = false := by
      first
      | exact unusable_of_nonlocal ([(0, 6), (0, 7), (1, 6), (1, 7), (2, 4), (2, 5), (3, 4), (3, 5)] : Labels 8) (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
      | decide +kernel
    have terminal8_8Flag5 : usableFast 8 ([(0, 7), (1, 3), (1, 4), (2, 3), (2, 4), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      first
      | exact unusable_of_nonlocal ([(0, 7), (1, 3), (1, 4), (2, 3), (2, 4), (5, 6), (5, 7), (6, 7)] : Labels 8) (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
      | decide +kernel
    have terminal8_8Flag6 : usableFast 8 ([(0, 2), (1, 6), (2, 6), (3, 4), (3, 5), (4, 7), (5, 7), (6, 7)] : Labels 8) = false := by
      first
      | exact unusable_of_nonlocal ([(0, 2), (1, 6), (2, 6), (3, 4), (3, 5), (4, 7), (5, 7), (6, 7)] : Labels 8) (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
      | decide +kernel
    have terminal8_8Flag7 : usableFast 8 ([(0, 3), (1, 2), (2, 3), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      first
      | exact unusable_of_nonlocal ([(0, 3), (1, 2), (2, 3), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)] : Labels 8) (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
      | decide +kernel
    simp [terminal8_8In, terminal8_8Out, terminal8_8Flag0, terminal8_8Flag1, terminal8_8Flag2, terminal8_8Flag3, terminal8_8Flag4, terminal8_8Flag5, terminal8_8Flag6, terminal8_8Flag7]
  rw [← checked]
  exact terminalCovers_filter terminal8_8In

def terminal8_16In : List (Labels 8) := [[(0, 7), (1, 6), (2, 3), (2, 7), (3, 7), (4, 5), (4, 6), (5, 6)], [(0, 2), (1, 7), (2, 3), (3, 4), (4, 7), (5, 6), (5, 7), (6, 7)], [(0, 2), (1, 6), (2, 6), (3, 4), (3, 7), (4, 7), (5, 6), (5, 7)], [(0, 3), (1, 5), (2, 6), (3, 5), (4, 6), (4, 7), (5, 7), (6, 7)], [(0, 3), (1, 6), (2, 7), (3, 6), (4, 5), (4, 7), (5, 7), (6, 7)], [(0, 2), (1, 7), (2, 7), (3, 4), (3, 6), (4, 5), (5, 7), (6, 7)], [(0, 7), (1, 6), (2, 5), (2, 7), (3, 4), (3, 7), (4, 6), (5, 6)], [(0, 2), (1, 6), (2, 7), (3, 4), (3, 6), (4, 7), (5, 6), (5, 7)]]
def terminal8_16Out : List (Labels 8) := [[(0, 7), (1, 6), (2, 5), (2, 7), (3, 4), (3, 7), (4, 6), (5, 6)]]
set_option maxHeartbeats 1400000 in
theorem terminal8_16 : TerminalCovers 8 terminal8_16In terminal8_16Out := by
  have checked : terminal8_16In.filter (usableFast 8) = terminal8_16Out := by
    have terminal8_16Flag6 : usableFast 8 ([(0, 7), (1, 6), (2, 5), (2, 7), (3, 4), (3, 7), (4, 6), (5, 6)] : Labels 8) = true := by
      exact usableFast_of_witness [(0, 7), (1, 6), (2, 5), (2, 7), (3, 4), (3, 7), (4, 6), (5, 6)] [1, 0, 4, 5, 2, 3, 7, 6] (by decide +kernel) (by decide +kernel)
    have terminal8_16Flag0 : usableFast 8 ([(0, 7), (1, 6), (2, 3), (2, 7), (3, 7), (4, 5), (4, 6), (5, 6)] : Labels 8) = false := by
      first
      | exact unusable_of_nonlocal ([(0, 7), (1, 6), (2, 3), (2, 7), (3, 7), (4, 5), (4, 6), (5, 6)] : Labels 8) (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
      | decide +kernel
    have terminal8_16Flag1 : usableFast 8 ([(0, 2), (1, 7), (2, 3), (3, 4), (4, 7), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      first
      | exact unusable_of_nonlocal ([(0, 2), (1, 7), (2, 3), (3, 4), (4, 7), (5, 6), (5, 7), (6, 7)] : Labels 8) (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
      | decide +kernel
    have terminal8_16Flag2 : usableFast 8 ([(0, 2), (1, 6), (2, 6), (3, 4), (3, 7), (4, 7), (5, 6), (5, 7)] : Labels 8) = false := by
      first
      | exact unusable_of_nonlocal ([(0, 2), (1, 6), (2, 6), (3, 4), (3, 7), (4, 7), (5, 6), (5, 7)] : Labels 8) (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
      | decide +kernel
    have terminal8_16Flag3 : usableFast 8 ([(0, 3), (1, 5), (2, 6), (3, 5), (4, 6), (4, 7), (5, 7), (6, 7)] : Labels 8) = false := by
      first
      | exact unusable_of_nonlocal ([(0, 3), (1, 5), (2, 6), (3, 5), (4, 6), (4, 7), (5, 7), (6, 7)] : Labels 8) (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
      | decide +kernel
    have terminal8_16Flag4 : usableFast 8 ([(0, 3), (1, 6), (2, 7), (3, 6), (4, 5), (4, 7), (5, 7), (6, 7)] : Labels 8) = false := by
      first
      | exact unusable_of_nonlocal ([(0, 3), (1, 6), (2, 7), (3, 6), (4, 5), (4, 7), (5, 7), (6, 7)] : Labels 8) (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
      | decide +kernel
    have terminal8_16Flag5 : usableFast 8 ([(0, 2), (1, 7), (2, 7), (3, 4), (3, 6), (4, 5), (5, 7), (6, 7)] : Labels 8) = false := by
      first
      | exact unusable_of_nonlocal ([(0, 2), (1, 7), (2, 7), (3, 4), (3, 6), (4, 5), (5, 7), (6, 7)] : Labels 8) (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
      | decide +kernel
    have terminal8_16Flag7 : usableFast 8 ([(0, 2), (1, 6), (2, 7), (3, 4), (3, 6), (4, 7), (5, 6), (5, 7)] : Labels 8) = false := by
      first
      | exact unusable_of_nonlocal ([(0, 2), (1, 6), (2, 7), (3, 4), (3, 6), (4, 7), (5, 6), (5, 7)] : Labels 8) (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
      | decide +kernel
    simp [terminal8_16In, terminal8_16Out, terminal8_16Flag0, terminal8_16Flag1, terminal8_16Flag2, terminal8_16Flag3, terminal8_16Flag4, terminal8_16Flag5, terminal8_16Flag6, terminal8_16Flag7]
  rw [← checked]
  exact terminalCovers_filter terminal8_16In

end AndresRezan.ConnectedCensus.EightOrder8
