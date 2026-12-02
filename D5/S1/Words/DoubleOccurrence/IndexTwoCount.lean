/- GID: D5/S1/Words/DoubleOccurrence/IndexTwoCount
   generality: G
   mirror-B: D5/B/S1/Words/DoubleOccurrence/IndexTwoCount
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: The index-two count of leximin double occurrence words is the cubic of Conjecture 6.1. -/

import D5.S1.Words.DoubleOccurrence.Summation
import D5.S1.Words.DoubleOccurrence.Histogram
import D5.S1.Words.DoubleOccurrence.Arithmetic

open scoped BigOperators

namespace DoubleOccurrence.FiniteCount

private theorem total_explicit (n : ℕ) :
    total n = explicitCount n := by
  unfold total explicitCount
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ]
  change
    (row 2 0 * ways n 2 0 + (row 2 1 * ways n 2 1 + (row 2 2 * ways n 2 2 +
      (row 2 3 * ways n 2 3 + (row 2 4 * ways n 2 4 + 0))))) +
    ((row 3 0 * ways n 3 0 + (row 3 1 * ways n 3 1 + (row 3 2 * ways n 3 2 +
      (row 3 3 * ways n 3 3 + (row 3 4 * ways n 3 4 + 0))))) +
    ((row 4 0 * ways n 4 0 + (row 4 1 * ways n 4 1 + (row 4 2 * ways n 4 2 +
      (row 4 3 * ways n 4 3 + (row 4 4 * ways n 4 4 + 0))))) + 0)) = _
  simp only [row_two, row_three, row_four]
  change
    (1 * ways n 2 0 + (8 * ways n 2 1 + (10 * ways n 2 2 +
      (0 * ways n 2 3 + (0 * ways n 2 4 + 0))))) +
    ((4 * ways n 3 0 + (32 * ways n 3 1 + (56 * ways n 3 2 +
      (28 * ways n 3 3 + (0 * ways n 3 4 + 0))))) +
    ((4 * ways n 4 0 + (24 * ways n 4 1 + (50 * ways n 4 2 +
      (44 * ways n 4 3 + (14 * ways n 4 4 + 0))))) + 0)) = _
  simp only [Nat.one_mul, Nat.zero_mul, Nat.add_zero, Nat.add_assoc]

/-- Cohen-Rider, Riehl and Wang Hu, arXiv:2612.00880v1, Conjecture 6.1. -/
theorem conjecture_6_1 (n : ℕ) (hn : 3 ≤ n) :
    Nat.card {w : List ℕ // OccursTwice w ∧ Leximin w ∧ IndexTwo w ∧ w.length = 2 * n} =
      (7 * n ^ 3 - 18 * n ^ 2 - 7 * n + 30) / 3 :=
  (sizeWord_card n).trans ((total_explicit n).trans (explicitCount_formula n hn))

end DoubleOccurrence.FiniteCount
