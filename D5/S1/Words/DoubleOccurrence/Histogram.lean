/- GID: D5/S1/Words/DoubleOccurrence/Histogram
   generality: G
   mirror-B: D5/B/S1/Words/DoubleOccurrence/Histogram
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The finite histogram counts the accepted templates with two to four pairs. -/

import D5.S1.Words.DoubleOccurrence.FiniteEnumeration
import Mathlib.Tactic.FinCases

namespace DoubleOccurrence.FiniteCount

def row (b : ℕ) (l : Fin 5) : ℕ := coefficient b l.val

theorem assignment_counts :
    (enumerate 2).length = 27 ∧ (enumerate 3).length = 405 ∧
      (enumerate 4).length = 8505 := by decide +kernel

theorem row_two (l : Fin 5) : row 2 l = ![1, 8, 10, 0, 0] l := by
  fin_cases l <;> decide +kernel

theorem row_three (l : Fin 5) : row 3 l = ![4, 32, 56, 28, 0] l := by
  fin_cases l <;> decide +kernel

/-- The coefficient after fixing the mate of slot zero. -/
def branchCoefficient (b : ℕ) (j : Fin (2 * b + 1)) (l : ℕ) :=
  (kinds.flatMap (fun a => (enumerate b).map fun t => t.insert j a)).countP
    (fun t => t.accepted && decide (t.longCount = l))

theorem coefficient_succ (b l : ℕ) :
    coefficient (b + 1) l = ((List.finRange (2 * b + 1)).map
      (fun j => branchCoefficient b j l)).sum := by
  simp only [coefficient, acceptedOf, ← List.countP_eq_length_filter,
    enumerate, List.countP_flatMap, Function.comp_def, branchCoefficient]
  rfl

private abbrev Counts := ℕ × ℕ × ℕ × ℕ × ℕ

private def bump (a : Counts) : ℕ → Counts
  | 0 => (a.1 + 1, a.2)
  | 1 => (a.1, a.2.1 + 1, a.2.2)
  | 2 => (a.1, a.2.1, a.2.2.1 + 1, a.2.2.2)
  | 3 => (a.1, a.2.1, a.2.2.1, a.2.2.2.1 + 1, a.2.2.2.2)
  | 4 => (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2 + 1)
  | _ => a

private def read (a : Counts) : Fin 5 → ℕ := ![a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2]

private theorem read_bump (a : Counts) (n : ℕ) (l : Fin 5) :
    read (bump a n) l = read a l + if n = l.val then 1 else 0 := by
  rcases n with _ | _ | _ | _ | _ | n
  all_goals fin_cases l
  all_goals rfl

private def bumpAccepted (a : Counts) (t : TypedMate k) : Counts :=
  if t.accepted then bump a t.longCount else a

private def histogram (ts : List (TypedMate k)) : Counts :=
  ts.foldl bumpAccepted (0, 0, 0, 0, 0)

private theorem fold_read (ts : List (TypedMate k)) (a : Counts) (l : Fin 5) :
    read (ts.foldl bumpAccepted a) l =
      read a l + ts.countP (fun t => t.accepted && decide (t.longCount = l.val)) := by
  induction ts generalizing a with
  | nil => simp
  | cons t ts ih =>
    rw [List.foldl_cons, ih, List.countP_cons]
    unfold bumpAccepted
    by_cases h : t.accepted = true
    · simp [h, read_bump]
      omega
    · simp [h]

private theorem histogram_read (ts : List (TypedMate k)) (l : Fin 5) :
    read (histogram ts) l = ts.countP (fun t => t.accepted && decide (t.longCount = l.val)) := by
  rw [histogram, fold_read]
  have h : read (0, 0, 0, 0, 0) l = 0 := by fin_cases l <;> rfl
  rw [h, Nat.zero_add]

private def branch (j : Fin 7) : List (TypedMate 8) :=
  kinds.flatMap fun a => (enumerate 3).map fun t => t.insert j a

private def branchTable : Fin 7 → Counts :=
  ![(0, 0, 0, 0, 0),
    (0, 0, 0, 0, 0),
    (1, 5, 9, 7, 2),
    (0, 2, 7, 8, 3),
    (1, 5, 9, 7, 2),
    (0, 0, 0, 0, 0),
    (2, 12, 25, 22, 7)]

private theorem branch_histogram_0 :
    histogram (branch 0) = (0, 0, 0, 0, 0) := by decide +kernel

private theorem branch_four_0 (l : Fin 5) :
    branchCoefficient 3 0 l.val = read (branchTable 0) l := by
  change (branch 0).countP _ = _
  rw [← histogram_read, branch_histogram_0]
  rfl

private theorem branch_histogram_1 :
    histogram (branch 1) = (0, 0, 0, 0, 0) := by decide +kernel

private theorem branch_four_1 (l : Fin 5) :
    branchCoefficient 3 1 l.val = read (branchTable 1) l := by
  change (branch 1).countP _ = _
  rw [← histogram_read, branch_histogram_1]
  rfl

private theorem branch_histogram_2 :
    histogram (branch 2) = (1, 5, 9, 7, 2) := by decide +kernel

private theorem branch_four_2 (l : Fin 5) :
    branchCoefficient 3 2 l.val = read (branchTable 2) l := by
  change (branch 2).countP _ = _
  rw [← histogram_read, branch_histogram_2]
  rfl

private theorem branch_histogram_3 :
    histogram (branch 3) = (0, 2, 7, 8, 3) := by decide +kernel

private theorem branch_four_3 (l : Fin 5) :
    branchCoefficient 3 3 l.val = read (branchTable 3) l := by
  change (branch 3).countP _ = _
  rw [← histogram_read, branch_histogram_3]
  rfl

private theorem branch_histogram_4 :
    histogram (branch 4) = (1, 5, 9, 7, 2) := by decide +kernel

private theorem branch_four_4 (l : Fin 5) :
    branchCoefficient 3 4 l.val = read (branchTable 4) l := by
  change (branch 4).countP _ = _
  rw [← histogram_read, branch_histogram_4]
  rfl

private theorem branch_histogram_5 :
    histogram (branch 5) = (0, 0, 0, 0, 0) := by decide +kernel

private theorem branch_four_5 (l : Fin 5) :
    branchCoefficient 3 5 l.val = read (branchTable 5) l := by
  change (branch 5).countP _ = _
  rw [← histogram_read, branch_histogram_5]
  rfl

private theorem branch_histogram_6 :
    histogram (branch 6) = (2, 12, 25, 22, 7) := by decide +kernel

private theorem branch_four_6 (l : Fin 5) :
    branchCoefficient 3 6 l.val = read (branchTable 6) l := by
  change (branch 6).countP _ = _
  rw [← histogram_read, branch_histogram_6]
  rfl

private theorem branch_four (j : Fin 7) (l : Fin 5) :
    branchCoefficient 3 j l.val = read (branchTable j) l := by
  fin_cases j
  · exact branch_four_0 l
  · exact branch_four_1 l
  · exact branch_four_2 l
  · exact branch_four_3 l
  · exact branch_four_4 l
  · exact branch_four_5 l
  · exact branch_four_6 l

theorem row_four (l : Fin 5) : row 4 l = ![4, 24, 50, 44, 14] l := by
  unfold row
  rw [show 4 = 3 + 1 by rfl, coefficient_succ]
  have h : (List.finRange 7).map (fun j => branchCoefficient 3 j l.val) =
      (List.finRange 7).map (fun j => read (branchTable j) l) :=
    List.map_congr_left (fun j _ => branch_four j l)
  rw [h]
  fin_cases l <;> decide +kernel

end DoubleOccurrence.FiniteCount
