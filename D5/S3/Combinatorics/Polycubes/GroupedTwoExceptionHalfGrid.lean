/- GID: D5/S3/Combinatorics/Polycubes/GroupedTwoExceptionHalfGrid
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Polycubes/GroupedTwoExceptionHalfGrid
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Algebra.Order.Round]
   utility: none
   digest: A two-point score gap with two exceptional occupied groups forces a half-grid witness. -/

import D5.S3.Combinatorics.Polycubes.GroupedTwoExceptionGap

/-! Half-grid witnesses for a two-point gap above the integer maximin. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Polycubes.GroupedTwoExceptionHalfGrid

open Finset
open D5.S3.Combinatorics.Polycubes
open GroupedFillTick IntervalGroupedScore IntervalRowFiber MembershipParityFill

/-- At even radius, any real threshold two points above the grid optimum has a half-grid
witness if all but two occupied membership columns have at most two changes. -/
theorem half_grid_of_two_point_gap {k m r : ℕ}
    (M : Finset (Finset (Fin k))) (rows : Fin (m + 1) → ↥M)
    (onto : Function.Surjective rows)
    (a b : ↥(groups M)) (ab : a ≠ b)
    (bound : ∀ g, g ≠ a → g ≠ b → (changes (groupMember rows) g).card ≤ 2)
    (even : r % 2 = 0) (p : ℤ) (grid : groupedBest M r rows = some p)
    (s : ℝ) (hs : s ∈ realScores M r rows) (gap : (p : ℝ) + 2 ≤ s) :
    ∃ z : ↥(groups M) → ℤ,
      (∀ g, 0 ≤ z g ∧ z g ≤ 2 * groupCapacity r g) ∧
      ∀ i, s ≤ originalRows (groupMember rows) (rowOffset M r (fun j => (rows j).val))
        (fun g => (z g : ℝ) / 2) i := by
  exact (GroupedTwoExceptionGap.midpoints_and_half_grid_of_two_point_gap
    M rows onto a b ab bound even p grid s hs gap).2

end D5.S3.Combinatorics.Polycubes.GroupedTwoExceptionHalfGrid
