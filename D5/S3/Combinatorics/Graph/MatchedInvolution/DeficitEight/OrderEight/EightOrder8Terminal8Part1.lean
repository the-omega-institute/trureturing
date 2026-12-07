/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderEight/EightOrder8Terminal8Part1
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderEight/EightOrder8Terminal8Part1
   mirror-E: none(waiver:deficit-eight-mathematical-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.paper_deficit_eight; instance=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderEight/EightOrder8Terminal8Part1.terminal8_24
   digest: The batch represents exactly the eligible graph isomorphism classes of its input. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderEight.EightOrder8Step0Part0
import D5.S3.Combinatorics.Graph.MatchedInvolution.WitnessTables
import D5.S3.Combinatorics.Graph.MatchedInvolution.TerminalChecks

namespace AndresRezan.ConnectedCensus.EightOrder8

def terminal8_24In : List (Labels 8) := [[(0, 3), (1, 2), (2, 7), (3, 6), (4, 6), (4, 7), (5, 6), (5, 7)], [(0, 6), (1, 5), (2, 7), (3, 4), (3, 6), (4, 5), (5, 7), (6, 7)], [(0, 3), (1, 6), (2, 7), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)], [(0, 3), (1, 5), (2, 6), (3, 7), (4, 5), (4, 7), (5, 6), (6, 7)], [(0, 3), (1, 6), (2, 5), (3, 4), (4, 7), (5, 6), (5, 7), (6, 7)], [(0, 3), (1, 4), (2, 7), (3, 6), (4, 7), (5, 6), (5, 7), (6, 7)], [(0, 7), (1, 6), (2, 5), (3, 4), (4, 6), (4, 7), (5, 6), (5, 7)], [(0, 4), (1, 6), (2, 5), (3, 7), (4, 7), (5, 6), (5, 7), (6, 7)]]
def terminal8_24Out : List (Labels 8) := [[(0, 3), (1, 2), (2, 7), (3, 6), (4, 6), (4, 7), (5, 6), (5, 7)], [(0, 7), (1, 6), (2, 5), (3, 4), (4, 6), (4, 7), (5, 6), (5, 7)]]
set_option maxHeartbeats 1400000 in
theorem terminal8_24 : TerminalCovers 8 terminal8_24In terminal8_24Out := by
  have checked : terminal8_24In.filter (usableFast 8) = terminal8_24Out := by
    have terminal8_24Flag0 : usableFast 8 ([(0, 3), (1, 2), (2, 7), (3, 6), (4, 6), (4, 7), (5, 6), (5, 7)] : Labels 8) = true := by
      exact usableFast_of_witness [(0, 3), (1, 2), (2, 7), (3, 6), (4, 6), (4, 7), (5, 6), (5, 7)] [1, 0, 3, 2, 4, 5, 7, 6] (by decide +kernel) (by decide +kernel)
    have terminal8_24Flag6 : usableFast 8 ([(0, 7), (1, 6), (2, 5), (3, 4), (4, 6), (4, 7), (5, 6), (5, 7)] : Labels 8) = true := by
      exact usableFast_of_witness [(0, 7), (1, 6), (2, 5), (3, 4), (4, 6), (4, 7), (5, 6), (5, 7)] [1, 0, 3, 2, 5, 4, 7, 6] (by decide +kernel) (by decide +kernel)
    have terminal8_24Flag1 : usableFast 8 ([(0, 6), (1, 5), (2, 7), (3, 4), (3, 6), (4, 5), (5, 7), (6, 7)] : Labels 8) = false := by
      first
      | exact unusable_of_nonlocal ([(0, 6), (1, 5), (2, 7), (3, 4), (3, 6), (4, 5), (5, 7), (6, 7)] : Labels 8) (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
      | decide +kernel
    have terminal8_24Flag2 : usableFast 8 ([(0, 3), (1, 6), (2, 7), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      first
      | exact unusable_of_nonlocal ([(0, 3), (1, 6), (2, 7), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)] : Labels 8) (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
      | decide +kernel
    have terminal8_24Flag3 : usableFast 8 ([(0, 3), (1, 5), (2, 6), (3, 7), (4, 5), (4, 7), (5, 6), (6, 7)] : Labels 8) = false := by
      first
      | exact unusable_of_nonlocal ([(0, 3), (1, 5), (2, 6), (3, 7), (4, 5), (4, 7), (5, 6), (6, 7)] : Labels 8) (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
      | decide +kernel
    have terminal8_24Flag4 : usableFast 8 ([(0, 3), (1, 6), (2, 5), (3, 4), (4, 7), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      first
      | exact unusable_of_nonlocal ([(0, 3), (1, 6), (2, 5), (3, 4), (4, 7), (5, 6), (5, 7), (6, 7)] : Labels 8) (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
      | decide +kernel
    have terminal8_24Flag5 : usableFast 8 ([(0, 3), (1, 4), (2, 7), (3, 6), (4, 7), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      first
      | exact unusable_of_nonlocal ([(0, 3), (1, 4), (2, 7), (3, 6), (4, 7), (5, 6), (5, 7), (6, 7)] : Labels 8) (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
      | decide +kernel
    have terminal8_24Flag7 : usableFast 8 ([(0, 4), (1, 6), (2, 5), (3, 7), (4, 7), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      first
      | exact unusable_of_nonlocal ([(0, 4), (1, 6), (2, 5), (3, 7), (4, 7), (5, 6), (5, 7), (6, 7)] : Labels 8) (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
      | decide +kernel
    simp [terminal8_24In, terminal8_24Out, terminal8_24Flag0, terminal8_24Flag1, terminal8_24Flag2, terminal8_24Flag3, terminal8_24Flag4, terminal8_24Flag5, terminal8_24Flag6, terminal8_24Flag7]
  rw [← checked]
  exact terminalCovers_filter terminal8_24In

def terminal8_32In : List (Labels 8) := [[(0, 3), (1, 2), (2, 6), (3, 6), (4, 5), (4, 7), (5, 7), (6, 7)], [(0, 3), (1, 2), (2, 7), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)], [(0, 2), (1, 3), (2, 4), (3, 7), (4, 7), (5, 6), (5, 7), (6, 7)], [(0, 4), (1, 3), (2, 6), (3, 7), (4, 7), (5, 6), (5, 7), (6, 7)], [(0, 4), (1, 3), (2, 5), (3, 7), (4, 6), (5, 6), (5, 7), (6, 7)], [(0, 1), (2, 3), (2, 4), (3, 7), (4, 6), (5, 6), (5, 7), (6, 7)], [(0, 1), (2, 5), (2, 7), (3, 4), (3, 7), (4, 6), (5, 6), (6, 7)], [(0, 1), (2, 3), (2, 7), (3, 6), (4, 6), (4, 7), (5, 6), (5, 7)]]
def terminal8_32Out : List (Labels 8) := [[(0, 3), (1, 2), (2, 7), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)]]
set_option maxHeartbeats 1400000 in
theorem terminal8_32 : TerminalCovers 8 terminal8_32In terminal8_32Out := by
  have checked : terminal8_32In.filter (usableFast 8) = terminal8_32Out := by
    have terminal8_32Flag1 : usableFast 8 ([(0, 3), (1, 2), (2, 7), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)] : Labels 8) = true := by
      exact usableFast_of_witness [(0, 3), (1, 2), (2, 7), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)] [1, 0, 3, 2, 4, 6, 5, 7] (by decide +kernel) (by decide +kernel)
    have terminal8_32Flag0 : usableFast 8 ([(0, 3), (1, 2), (2, 6), (3, 6), (4, 5), (4, 7), (5, 7), (6, 7)] : Labels 8) = false := by
      first
      | exact unusable_of_nonlocal ([(0, 3), (1, 2), (2, 6), (3, 6), (4, 5), (4, 7), (5, 7), (6, 7)] : Labels 8) (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
      | decide +kernel
    have terminal8_32Flag2 : usableFast 8 ([(0, 2), (1, 3), (2, 4), (3, 7), (4, 7), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      first
      | exact unusable_of_nonlocal ([(0, 2), (1, 3), (2, 4), (3, 7), (4, 7), (5, 6), (5, 7), (6, 7)] : Labels 8) (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
      | decide +kernel
    have terminal8_32Flag3 : usableFast 8 ([(0, 4), (1, 3), (2, 6), (3, 7), (4, 7), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      first
      | exact unusable_of_nonlocal ([(0, 4), (1, 3), (2, 6), (3, 7), (4, 7), (5, 6), (5, 7), (6, 7)] : Labels 8) (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
      | decide +kernel
    have terminal8_32Flag4 : usableFast 8 ([(0, 4), (1, 3), (2, 5), (3, 7), (4, 6), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      first
      | exact unusable_of_nonlocal ([(0, 4), (1, 3), (2, 5), (3, 7), (4, 6), (5, 6), (5, 7), (6, 7)] : Labels 8) (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
      | decide +kernel
    have terminal8_32Flag5 : usableFast 8 ([(0, 1), (2, 3), (2, 4), (3, 7), (4, 6), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      first
      | exact unusable_of_nonlocal ([(0, 1), (2, 3), (2, 4), (3, 7), (4, 6), (5, 6), (5, 7), (6, 7)] : Labels 8) (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
      | decide +kernel
    have terminal8_32Flag6 : usableFast 8 ([(0, 1), (2, 5), (2, 7), (3, 4), (3, 7), (4, 6), (5, 6), (6, 7)] : Labels 8) = false := by
      first
      | exact unusable_of_nonlocal ([(0, 1), (2, 5), (2, 7), (3, 4), (3, 7), (4, 6), (5, 6), (6, 7)] : Labels 8) (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
      | decide +kernel
    have terminal8_32Flag7 : usableFast 8 ([(0, 1), (2, 3), (2, 7), (3, 6), (4, 6), (4, 7), (5, 6), (5, 7)] : Labels 8) = false := by
      first
      | exact unusable_of_nonlocal ([(0, 1), (2, 3), (2, 7), (3, 6), (4, 6), (4, 7), (5, 6), (5, 7)] : Labels 8) (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
      | decide +kernel
    simp [terminal8_32In, terminal8_32Out, terminal8_32Flag0, terminal8_32Flag1, terminal8_32Flag2, terminal8_32Flag3, terminal8_32Flag4, terminal8_32Flag5, terminal8_32Flag6, terminal8_32Flag7]
  rw [← checked]
  exact terminalCovers_filter terminal8_32In

def terminal8_40In : List (Labels 8) := [[(0, 1), (2, 5), (3, 5), (3, 6), (4, 6), (4, 7), (5, 7), (6, 7)], [(0, 1), (2, 7), (3, 4), (3, 6), (4, 7), (5, 6), (5, 7), (6, 7)], [(0, 1), (2, 5), (3, 4), (3, 7), (4, 6), (5, 6), (5, 7), (6, 7)], [(0, 1), (2, 3), (2, 7), (3, 7), (4, 5), (4, 6), (5, 6), (6, 7)], [(0, 1), (2, 3), (2, 4), (3, 7), (4, 7), (5, 6), (5, 7), (6, 7)], [(0, 1), (2, 6), (3, 4), (3, 7), (4, 7), (5, 6), (5, 7), (6, 7)], [(0, 1), (2, 3), (3, 5), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)], [(0, 1), (2, 5), (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)]]
def terminal8_40Out : List (Labels 8) := []
set_option maxHeartbeats 1400000 in
theorem terminal8_40 : TerminalCovers 8 terminal8_40In terminal8_40Out := by
  have checked : terminal8_40In.filter (usableFast 8) = terminal8_40Out := by
    have terminal8_40Flag0 : usableFast 8 ([(0, 1), (2, 5), (3, 5), (3, 6), (4, 6), (4, 7), (5, 7), (6, 7)] : Labels 8) = false := by
      first
      | exact unusable_of_nonlocal ([(0, 1), (2, 5), (3, 5), (3, 6), (4, 6), (4, 7), (5, 7), (6, 7)] : Labels 8) (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
      | decide +kernel
    have terminal8_40Flag1 : usableFast 8 ([(0, 1), (2, 7), (3, 4), (3, 6), (4, 7), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      first
      | exact unusable_of_nonlocal ([(0, 1), (2, 7), (3, 4), (3, 6), (4, 7), (5, 6), (5, 7), (6, 7)] : Labels 8) (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
      | decide +kernel
    have terminal8_40Flag2 : usableFast 8 ([(0, 1), (2, 5), (3, 4), (3, 7), (4, 6), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      first
      | exact unusable_of_nonlocal ([(0, 1), (2, 5), (3, 4), (3, 7), (4, 6), (5, 6), (5, 7), (6, 7)] : Labels 8) (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
      | decide +kernel
    have terminal8_40Flag3 : usableFast 8 ([(0, 1), (2, 3), (2, 7), (3, 7), (4, 5), (4, 6), (5, 6), (6, 7)] : Labels 8) = false := by
      first
      | exact unusable_of_nonlocal ([(0, 1), (2, 3), (2, 7), (3, 7), (4, 5), (4, 6), (5, 6), (6, 7)] : Labels 8) (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
      | decide +kernel
    have terminal8_40Flag4 : usableFast 8 ([(0, 1), (2, 3), (2, 4), (3, 7), (4, 7), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      first
      | exact unusable_of_nonlocal ([(0, 1), (2, 3), (2, 4), (3, 7), (4, 7), (5, 6), (5, 7), (6, 7)] : Labels 8) (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
      | decide +kernel
    have terminal8_40Flag5 : usableFast 8 ([(0, 1), (2, 6), (3, 4), (3, 7), (4, 7), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      first
      | exact unusable_of_nonlocal ([(0, 1), (2, 6), (3, 4), (3, 7), (4, 7), (5, 6), (5, 7), (6, 7)] : Labels 8) (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
      | decide +kernel
    have terminal8_40Flag6 : usableFast 8 ([(0, 1), (2, 3), (3, 5), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)] : Labels 8) = false := by
      first
      | exact unusable_of_nonlocal ([(0, 1), (2, 3), (3, 5), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)] : Labels 8) (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
      | decide +kernel
    have terminal8_40Flag7 : usableFast 8 ([(0, 1), (2, 5), (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)] : Labels 8) = false := by
      first
      | exact unusable_of_nonlocal ([(0, 1), (2, 5), (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)] : Labels 8) (localFast_false_of_search (by decide +kernel)) (by decide +kernel)
      | decide +kernel
    simp [terminal8_40In, terminal8_40Out, terminal8_40Flag0, terminal8_40Flag1, terminal8_40Flag2, terminal8_40Flag3, terminal8_40Flag4, terminal8_40Flag5, terminal8_40Flag6, terminal8_40Flag7]
  rw [← checked]
  exact terminalCovers_filter terminal8_40In

end AndresRezan.ConnectedCensus.EightOrder8
