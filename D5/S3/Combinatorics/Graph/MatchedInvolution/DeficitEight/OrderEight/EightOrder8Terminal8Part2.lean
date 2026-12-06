/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderEight/EightOrder8Terminal8Part2
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderEight/EightOrder8Terminal8Part2
   mirror-E: none(waiver:deficit-eight-mathematical-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.paper_deficit_eight; instance=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderEight/EightOrder8Terminal8Part2.terminal8_48
   digest: The batch represents exactly the eligible graph isomorphism classes of its input. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderEight.EightOrder8Step0Part0
import D5.S3.Combinatorics.Graph.MatchedInvolution.WitnessTables
import D5.S3.Combinatorics.Graph.MatchedInvolution.TerminalChecks

namespace AndresRezan.ConnectedCensus.EightOrder8

def terminal8_48In : List (Labels 8) := [[(0, 1), (2, 3), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)], [(0, 1), (2, 5), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)], [(0, 1), (2, 5), (3, 4), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)], [(0, 4), (1, 3), (2, 7), (3, 7), (4, 7), (5, 6), (5, 7), (6, 7)], [(0, 1), (2, 7), (3, 6), (3, 7), (4, 5), (4, 7), (5, 7), (6, 7)], [(0, 3), (1, 2), (4, 5), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)], [(0, 6), (0, 7), (1, 2), (1, 7), (2, 6), (3, 4), (3, 5), (4, 5)], [(0, 7), (1, 2), (1, 3), (2, 3), (4, 5), (4, 6), (5, 7), (6, 7)]]
def terminal8_48Out : List (Labels 8) := []
set_option maxHeartbeats 1400000 in
theorem terminal8_48 : TerminalCovers 8 terminal8_48In terminal8_48Out := by
  have checked : terminal8_48In.filter (usableFast 8) = terminal8_48Out := by
    have terminal8_48Flag0 : usableFast 8 ([(0, 1), (2, 3), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      first
      | exact unusable_of_nonlocal ([(0, 1), (2, 3), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)] : Labels 8) (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
      | decide +kernel
    have terminal8_48Flag1 : usableFast 8 ([(0, 1), (2, 5), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      first
      | exact unusable_of_nonlocal ([(0, 1), (2, 5), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)] : Labels 8) (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
      | decide +kernel
    have terminal8_48Flag2 : usableFast 8 ([(0, 1), (2, 5), (3, 4), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      first
      | exact unusable_of_nonlocal ([(0, 1), (2, 5), (3, 4), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)] : Labels 8) (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
      | decide +kernel
    have terminal8_48Flag3 : usableFast 8 ([(0, 4), (1, 3), (2, 7), (3, 7), (4, 7), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      first
      | exact unusable_of_nonlocal ([(0, 4), (1, 3), (2, 7), (3, 7), (4, 7), (5, 6), (5, 7), (6, 7)] : Labels 8) (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
      | decide +kernel
    have terminal8_48Flag4 : usableFast 8 ([(0, 1), (2, 7), (3, 6), (3, 7), (4, 5), (4, 7), (5, 7), (6, 7)] : Labels 8) = false := by
      first
      | exact unusable_of_nonlocal ([(0, 1), (2, 7), (3, 6), (3, 7), (4, 5), (4, 7), (5, 7), (6, 7)] : Labels 8) (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
      | decide +kernel
    have terminal8_48Flag5 : usableFast 8 ([(0, 3), (1, 2), (4, 5), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      first
      | exact unusable_of_nonlocal ([(0, 3), (1, 2), (4, 5), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)] : Labels 8) (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
      | decide +kernel
    have terminal8_48Flag6 : usableFast 8 ([(0, 6), (0, 7), (1, 2), (1, 7), (2, 6), (3, 4), (3, 5), (4, 5)] : Labels 8) = false := by
      first
      | exact unusable_of_nonlocal ([(0, 6), (0, 7), (1, 2), (1, 7), (2, 6), (3, 4), (3, 5), (4, 5)] : Labels 8) (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
      | decide +kernel
    have terminal8_48Flag7 : usableFast 8 ([(0, 7), (1, 2), (1, 3), (2, 3), (4, 5), (4, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      first
      | exact unusable_of_nonlocal ([(0, 7), (1, 2), (1, 3), (2, 3), (4, 5), (4, 6), (5, 7), (6, 7)] : Labels 8) (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
      | decide +kernel
    simp [terminal8_48In, terminal8_48Out, terminal8_48Flag0, terminal8_48Flag1, terminal8_48Flag2, terminal8_48Flag3, terminal8_48Flag4, terminal8_48Flag5, terminal8_48Flag6, terminal8_48Flag7]
  rw [← checked]
  exact terminalCovers_filter terminal8_48In

def terminal8_56In : List (Labels 8) := [[(0, 1), (1, 7), (2, 3), (2, 4), (3, 4), (5, 6), (5, 7), (6, 7)], [(0, 7), (1, 6), (2, 3), (2, 4), (3, 4), (5, 6), (5, 7), (6, 7)], [(0, 2), (1, 6), (2, 3), (3, 6), (4, 5), (4, 7), (5, 7), (6, 7)], [(0, 7), (1, 6), (2, 3), (2, 4), (3, 7), (4, 6), (5, 6), (5, 7)], [(0, 2), (1, 7), (2, 4), (3, 5), (3, 6), (4, 7), (5, 7), (6, 7)], [(0, 2), (1, 6), (2, 3), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)], [(0, 5), (1, 7), (2, 6), (3, 5), (3, 7), (4, 5), (4, 6), (6, 7)], [(0, 3), (1, 6), (2, 5), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)]]
def terminal8_56Out : List (Labels 8) := [[(0, 7), (1, 6), (2, 3), (2, 4), (3, 7), (4, 6), (5, 6), (5, 7)]]
set_option maxHeartbeats 1400000 in
theorem terminal8_56 : TerminalCovers 8 terminal8_56In terminal8_56Out := by
  have checked : terminal8_56In.filter (usableFast 8) = terminal8_56Out := by
    have terminal8_56Flag3 : usableFast 8 ([(0, 7), (1, 6), (2, 3), (2, 4), (3, 7), (4, 6), (5, 6), (5, 7)] : Labels 8) = true := by
      exact usableFast_of_witness [(0, 7), (1, 6), (2, 3), (2, 4), (3, 7), (4, 6), (5, 6), (5, 7)] [1, 0, 2, 4, 3, 5, 7, 6] (by decide +kernel) (by decide +kernel)
    have terminal8_56Flag0 : usableFast 8 ([(0, 1), (1, 7), (2, 3), (2, 4), (3, 4), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      first
      | exact unusable_of_nonlocal ([(0, 1), (1, 7), (2, 3), (2, 4), (3, 4), (5, 6), (5, 7), (6, 7)] : Labels 8) (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
      | decide +kernel
    have terminal8_56Flag1 : usableFast 8 ([(0, 7), (1, 6), (2, 3), (2, 4), (3, 4), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      first
      | exact unusable_of_nonlocal ([(0, 7), (1, 6), (2, 3), (2, 4), (3, 4), (5, 6), (5, 7), (6, 7)] : Labels 8) (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
      | decide +kernel
    have terminal8_56Flag2 : usableFast 8 ([(0, 2), (1, 6), (2, 3), (3, 6), (4, 5), (4, 7), (5, 7), (6, 7)] : Labels 8) = false := by
      first
      | exact unusable_of_nonlocal ([(0, 2), (1, 6), (2, 3), (3, 6), (4, 5), (4, 7), (5, 7), (6, 7)] : Labels 8) (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
      | decide +kernel
    have terminal8_56Flag4 : usableFast 8 ([(0, 2), (1, 7), (2, 4), (3, 5), (3, 6), (4, 7), (5, 7), (6, 7)] : Labels 8) = false := by
      first
      | exact unusable_of_nonlocal ([(0, 2), (1, 7), (2, 4), (3, 5), (3, 6), (4, 7), (5, 7), (6, 7)] : Labels 8) (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
      | decide +kernel
    have terminal8_56Flag5 : usableFast 8 ([(0, 2), (1, 6), (2, 3), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)] : Labels 8) = false := by
      first
      | exact unusable_of_nonlocal ([(0, 2), (1, 6), (2, 3), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)] : Labels 8) (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
      | decide +kernel
    have terminal8_56Flag6 : usableFast 8 ([(0, 5), (1, 7), (2, 6), (3, 5), (3, 7), (4, 5), (4, 6), (6, 7)] : Labels 8) = false := by
      first
      | exact unusable_of_nonlocal ([(0, 5), (1, 7), (2, 6), (3, 5), (3, 7), (4, 5), (4, 6), (6, 7)] : Labels 8) (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
      | decide +kernel
    have terminal8_56Flag7 : usableFast 8 ([(0, 3), (1, 6), (2, 5), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      first
      | exact unusable_of_nonlocal ([(0, 3), (1, 6), (2, 5), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)] : Labels 8) (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
      | decide +kernel
    simp [terminal8_56In, terminal8_56Out, terminal8_56Flag0, terminal8_56Flag1, terminal8_56Flag2, terminal8_56Flag3, terminal8_56Flag4, terminal8_56Flag5, terminal8_56Flag6, terminal8_56Flag7]
  rw [← checked]
  exact terminalCovers_filter terminal8_56In

def terminal8_64In : List (Labels 8) := [[(0, 3), (1, 6), (2, 7), (3, 4), (4, 7), (5, 6), (5, 7), (6, 7)], [(0, 6), (1, 6), (2, 3), (2, 5), (3, 4), (4, 7), (5, 7), (6, 7)], [(0, 2), (1, 2), (3, 4), (3, 7), (4, 6), (5, 6), (5, 7), (6, 7)], [(0, 6), (1, 6), (2, 3), (2, 6), (3, 7), (4, 5), (4, 7), (5, 7)], [(0, 6), (1, 6), (2, 3), (2, 4), (3, 7), (4, 7), (5, 6), (5, 7)], [(0, 7), (1, 7), (2, 3), (2, 4), (3, 6), (4, 5), (5, 7), (6, 7)], [(0, 5), (1, 5), (2, 6), (3, 5), (3, 7), (4, 6), (4, 7), (6, 7)], [(0, 5), (1, 5), (2, 6), (3, 4), (3, 6), (4, 7), (5, 7), (6, 7)]]
def terminal8_64Out : List (Labels 8) := [[(0, 7), (1, 7), (2, 3), (2, 4), (3, 6), (4, 5), (5, 7), (6, 7)]]
set_option maxHeartbeats 1400000 in
theorem terminal8_64 : TerminalCovers 8 terminal8_64In terminal8_64Out := by
  have checked : terminal8_64In.filter (usableFast 8) = terminal8_64Out := by
    have terminal8_64Flag5 : usableFast 8 ([(0, 7), (1, 7), (2, 3), (2, 4), (3, 6), (4, 5), (5, 7), (6, 7)] : Labels 8) = true := by
      exact usableFast_of_witness [(0, 7), (1, 7), (2, 3), (2, 4), (3, 6), (4, 5), (5, 7), (6, 7)] [1, 0, 2, 4, 3, 6, 5, 7] (by decide +kernel) (by decide +kernel)
    have terminal8_64Flag0 : usableFast 8 ([(0, 3), (1, 6), (2, 7), (3, 4), (4, 7), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      first
      | exact unusable_of_nonlocal ([(0, 3), (1, 6), (2, 7), (3, 4), (4, 7), (5, 6), (5, 7), (6, 7)] : Labels 8) (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
      | decide +kernel
    have terminal8_64Flag1 : usableFast 8 ([(0, 6), (1, 6), (2, 3), (2, 5), (3, 4), (4, 7), (5, 7), (6, 7)] : Labels 8) = false := by
      first
      | exact unusable_of_nonlocal ([(0, 6), (1, 6), (2, 3), (2, 5), (3, 4), (4, 7), (5, 7), (6, 7)] : Labels 8) (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
      | decide +kernel
    have terminal8_64Flag2 : usableFast 8 ([(0, 2), (1, 2), (3, 4), (3, 7), (4, 6), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      first
      | exact unusable_of_nonlocal ([(0, 2), (1, 2), (3, 4), (3, 7), (4, 6), (5, 6), (5, 7), (6, 7)] : Labels 8) (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
      | decide +kernel
    have terminal8_64Flag3 : usableFast 8 ([(0, 6), (1, 6), (2, 3), (2, 6), (3, 7), (4, 5), (4, 7), (5, 7)] : Labels 8) = false := by
      first
      | exact unusable_of_nonlocal ([(0, 6), (1, 6), (2, 3), (2, 6), (3, 7), (4, 5), (4, 7), (5, 7)] : Labels 8) (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
      | decide +kernel
    have terminal8_64Flag4 : usableFast 8 ([(0, 6), (1, 6), (2, 3), (2, 4), (3, 7), (4, 7), (5, 6), (5, 7)] : Labels 8) = false := by
      first
      | exact unusable_of_nonlocal ([(0, 6), (1, 6), (2, 3), (2, 4), (3, 7), (4, 7), (5, 6), (5, 7)] : Labels 8) (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
      | decide +kernel
    have terminal8_64Flag6 : usableFast 8 ([(0, 5), (1, 5), (2, 6), (3, 5), (3, 7), (4, 6), (4, 7), (6, 7)] : Labels 8) = false := by
      first
      | exact unusable_of_nonlocal ([(0, 5), (1, 5), (2, 6), (3, 5), (3, 7), (4, 6), (4, 7), (6, 7)] : Labels 8) (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
      | decide +kernel
    have terminal8_64Flag7 : usableFast 8 ([(0, 5), (1, 5), (2, 6), (3, 4), (3, 6), (4, 7), (5, 7), (6, 7)] : Labels 8) = false := by
      first
      | exact unusable_of_nonlocal ([(0, 5), (1, 5), (2, 6), (3, 4), (3, 6), (4, 7), (5, 7), (6, 7)] : Labels 8) (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
      | decide +kernel
    simp [terminal8_64In, terminal8_64Out, terminal8_64Flag0, terminal8_64Flag1, terminal8_64Flag2, terminal8_64Flag3, terminal8_64Flag4, terminal8_64Flag5, terminal8_64Flag6, terminal8_64Flag7]
  rw [← checked]
  exact terminalCovers_filter terminal8_64In

end AndresRezan.ConnectedCensus.EightOrder8
