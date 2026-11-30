/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9UniqueCutWord
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Bit operations detect each vertex with exactly one neighbour across a transverse colour cut. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9MonochromaticProfiles
import Mathlib.Data.Nat.Bitwise

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9UniqueCutWord

open Finset
open scoped BigOperators
open Q9MonochromaticProfiles (Mask maskFlip)

private def shifted (z : ℕ) : Fin 4 → ℕ
  | 0 => ((z &&& 21845) <<< 1) ||| ((z &&& 43690) >>> 1)
  | 1 => ((z &&& 13107) <<< 2) ||| ((z &&& 52428) >>> 2)
  | 2 => ((z &&& 3855) <<< 4) ||| ((z &&& 61680) >>> 4)
  | 3 => ((z &&& 255) <<< 8) ||| ((z &&& 65280) >>> 8)

set_option linter.unusedSimpArgs false in
private theorem testBit_shifted (z : ℕ) (i : Fin 4) (p : Mask) :
    (shifted z i).testBit p.val = z.testBit (maskFlip p i).val := by
  fin_cases i <;> fin_cases p
  · change (Nat.testBit (((z &&& 21845) <<< 1) ||| ((z &&& 43690) >>> 1)) 0) = z.testBit 1
    rw [Nat.testBit_lor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    simp only [Nat.testBit_land]
    change ((decide (1 ≤ 0) && (z.testBit 0 && (21845 : ℕ).testBit 0)) ||
        (z.testBit 1 && (43690 : ℕ).testBit 1)) = z.testBit 1
    simp only [show decide (1 ≤ 0) = false from rfl,
      show (21845 : ℕ).testBit 0 = true from rfl,
      show (43690 : ℕ).testBit 1 = true from rfl,
      Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.true_or,
      Bool.false_or, Bool.or_false, Bool.or_true]
  · change (Nat.testBit (((z &&& 21845) <<< 1) ||| ((z &&& 43690) >>> 1)) 1) = z.testBit 0
    rw [Nat.testBit_lor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    simp only [Nat.testBit_land]
    change ((decide (1 ≤ 1) && (z.testBit 0 && (21845 : ℕ).testBit 0)) ||
        (z.testBit 2 && (43690 : ℕ).testBit 2)) = z.testBit 0
    simp only [show decide (1 ≤ 1) = true from rfl,
      show (21845 : ℕ).testBit 0 = true from rfl,
      show (43690 : ℕ).testBit 2 = false from rfl,
      Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.true_or,
      Bool.false_or, Bool.or_false, Bool.or_true]
  · change (Nat.testBit (((z &&& 21845) <<< 1) ||| ((z &&& 43690) >>> 1)) 2) = z.testBit 3
    rw [Nat.testBit_lor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    simp only [Nat.testBit_land]
    change ((decide (1 ≤ 2) && (z.testBit 1 && (21845 : ℕ).testBit 1)) ||
        (z.testBit 3 && (43690 : ℕ).testBit 3)) = z.testBit 3
    simp only [show decide (1 ≤ 2) = true from rfl,
      show (21845 : ℕ).testBit 1 = false from rfl,
      show (43690 : ℕ).testBit 3 = true from rfl,
      Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.true_or,
      Bool.false_or, Bool.or_false, Bool.or_true]
  · change (Nat.testBit (((z &&& 21845) <<< 1) ||| ((z &&& 43690) >>> 1)) 3) = z.testBit 2
    rw [Nat.testBit_lor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    simp only [Nat.testBit_land]
    change ((decide (1 ≤ 3) && (z.testBit 2 && (21845 : ℕ).testBit 2)) ||
        (z.testBit 4 && (43690 : ℕ).testBit 4)) = z.testBit 2
    simp only [show decide (1 ≤ 3) = true from rfl,
      show (21845 : ℕ).testBit 2 = true from rfl,
      show (43690 : ℕ).testBit 4 = false from rfl,
      Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.true_or,
      Bool.false_or, Bool.or_false, Bool.or_true]
  · change (Nat.testBit (((z &&& 21845) <<< 1) ||| ((z &&& 43690) >>> 1)) 4) = z.testBit 5
    rw [Nat.testBit_lor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    simp only [Nat.testBit_land]
    change ((decide (1 ≤ 4) && (z.testBit 3 && (21845 : ℕ).testBit 3)) ||
        (z.testBit 5 && (43690 : ℕ).testBit 5)) = z.testBit 5
    simp only [show decide (1 ≤ 4) = true from rfl,
      show (21845 : ℕ).testBit 3 = false from rfl,
      show (43690 : ℕ).testBit 5 = true from rfl,
      Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.true_or,
      Bool.false_or, Bool.or_false, Bool.or_true]
  · change (Nat.testBit (((z &&& 21845) <<< 1) ||| ((z &&& 43690) >>> 1)) 5) = z.testBit 4
    rw [Nat.testBit_lor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    simp only [Nat.testBit_land]
    change ((decide (1 ≤ 5) && (z.testBit 4 && (21845 : ℕ).testBit 4)) ||
        (z.testBit 6 && (43690 : ℕ).testBit 6)) = z.testBit 4
    simp only [show decide (1 ≤ 5) = true from rfl,
      show (21845 : ℕ).testBit 4 = true from rfl,
      show (43690 : ℕ).testBit 6 = false from rfl,
      Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.true_or,
      Bool.false_or, Bool.or_false, Bool.or_true]
  · change (Nat.testBit (((z &&& 21845) <<< 1) ||| ((z &&& 43690) >>> 1)) 6) = z.testBit 7
    rw [Nat.testBit_lor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    simp only [Nat.testBit_land]
    change ((decide (1 ≤ 6) && (z.testBit 5 && (21845 : ℕ).testBit 5)) ||
        (z.testBit 7 && (43690 : ℕ).testBit 7)) = z.testBit 7
    simp only [show decide (1 ≤ 6) = true from rfl,
      show (21845 : ℕ).testBit 5 = false from rfl,
      show (43690 : ℕ).testBit 7 = true from rfl,
      Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.true_or,
      Bool.false_or, Bool.or_false, Bool.or_true]
  · change (Nat.testBit (((z &&& 21845) <<< 1) ||| ((z &&& 43690) >>> 1)) 7) = z.testBit 6
    rw [Nat.testBit_lor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    simp only [Nat.testBit_land]
    change ((decide (1 ≤ 7) && (z.testBit 6 && (21845 : ℕ).testBit 6)) ||
        (z.testBit 8 && (43690 : ℕ).testBit 8)) = z.testBit 6
    simp only [show decide (1 ≤ 7) = true from rfl,
      show (21845 : ℕ).testBit 6 = true from rfl,
      show (43690 : ℕ).testBit 8 = false from rfl,
      Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.true_or,
      Bool.false_or, Bool.or_false, Bool.or_true]
  · change (Nat.testBit (((z &&& 21845) <<< 1) ||| ((z &&& 43690) >>> 1)) 8) = z.testBit 9
    rw [Nat.testBit_lor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    simp only [Nat.testBit_land]
    change ((decide (1 ≤ 8) && (z.testBit 7 && (21845 : ℕ).testBit 7)) ||
        (z.testBit 9 && (43690 : ℕ).testBit 9)) = z.testBit 9
    simp only [show decide (1 ≤ 8) = true from rfl,
      show (21845 : ℕ).testBit 7 = false from rfl,
      show (43690 : ℕ).testBit 9 = true from rfl,
      Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.true_or,
      Bool.false_or, Bool.or_false, Bool.or_true]
  · change (Nat.testBit (((z &&& 21845) <<< 1) ||| ((z &&& 43690) >>> 1)) 9) = z.testBit 8
    rw [Nat.testBit_lor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    simp only [Nat.testBit_land]
    change ((decide (1 ≤ 9) && (z.testBit 8 && (21845 : ℕ).testBit 8)) ||
        (z.testBit 10 && (43690 : ℕ).testBit 10)) = z.testBit 8
    simp only [show decide (1 ≤ 9) = true from rfl,
      show (21845 : ℕ).testBit 8 = true from rfl,
      show (43690 : ℕ).testBit 10 = false from rfl,
      Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.true_or,
      Bool.false_or, Bool.or_false, Bool.or_true]
  · change (Nat.testBit (((z &&& 21845) <<< 1) ||| ((z &&& 43690) >>> 1)) 10) = z.testBit 11
    rw [Nat.testBit_lor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    simp only [Nat.testBit_land]
    change ((decide (1 ≤ 10) && (z.testBit 9 && (21845 : ℕ).testBit 9)) ||
        (z.testBit 11 && (43690 : ℕ).testBit 11)) = z.testBit 11
    simp only [show decide (1 ≤ 10) = true from rfl,
      show (21845 : ℕ).testBit 9 = false from rfl,
      show (43690 : ℕ).testBit 11 = true from rfl,
      Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.true_or,
      Bool.false_or, Bool.or_false, Bool.or_true]
  · change (Nat.testBit (((z &&& 21845) <<< 1) ||| ((z &&& 43690) >>> 1)) 11) = z.testBit 10
    rw [Nat.testBit_lor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    simp only [Nat.testBit_land]
    change ((decide (1 ≤ 11) && (z.testBit 10 && (21845 : ℕ).testBit 10)) ||
        (z.testBit 12 && (43690 : ℕ).testBit 12)) = z.testBit 10
    simp only [show decide (1 ≤ 11) = true from rfl,
      show (21845 : ℕ).testBit 10 = true from rfl,
      show (43690 : ℕ).testBit 12 = false from rfl,
      Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.true_or,
      Bool.false_or, Bool.or_false, Bool.or_true]
  · change (Nat.testBit (((z &&& 21845) <<< 1) ||| ((z &&& 43690) >>> 1)) 12) = z.testBit 13
    rw [Nat.testBit_lor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    simp only [Nat.testBit_land]
    change ((decide (1 ≤ 12) && (z.testBit 11 && (21845 : ℕ).testBit 11)) ||
        (z.testBit 13 && (43690 : ℕ).testBit 13)) = z.testBit 13
    simp only [show decide (1 ≤ 12) = true from rfl,
      show (21845 : ℕ).testBit 11 = false from rfl,
      show (43690 : ℕ).testBit 13 = true from rfl,
      Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.true_or,
      Bool.false_or, Bool.or_false, Bool.or_true]
  · change (Nat.testBit (((z &&& 21845) <<< 1) ||| ((z &&& 43690) >>> 1)) 13) = z.testBit 12
    rw [Nat.testBit_lor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    simp only [Nat.testBit_land]
    change ((decide (1 ≤ 13) && (z.testBit 12 && (21845 : ℕ).testBit 12)) ||
        (z.testBit 14 && (43690 : ℕ).testBit 14)) = z.testBit 12
    simp only [show decide (1 ≤ 13) = true from rfl,
      show (21845 : ℕ).testBit 12 = true from rfl,
      show (43690 : ℕ).testBit 14 = false from rfl,
      Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.true_or,
      Bool.false_or, Bool.or_false, Bool.or_true]
  · change (Nat.testBit (((z &&& 21845) <<< 1) ||| ((z &&& 43690) >>> 1)) 14) = z.testBit 15
    rw [Nat.testBit_lor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    simp only [Nat.testBit_land]
    change ((decide (1 ≤ 14) && (z.testBit 13 && (21845 : ℕ).testBit 13)) ||
        (z.testBit 15 && (43690 : ℕ).testBit 15)) = z.testBit 15
    simp only [show decide (1 ≤ 14) = true from rfl,
      show (21845 : ℕ).testBit 13 = false from rfl,
      show (43690 : ℕ).testBit 15 = true from rfl,
      Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.true_or,
      Bool.false_or, Bool.or_false, Bool.or_true]
  · change (Nat.testBit (((z &&& 21845) <<< 1) ||| ((z &&& 43690) >>> 1)) 15) = z.testBit 14
    rw [Nat.testBit_lor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    simp only [Nat.testBit_land]
    change ((decide (1 ≤ 15) && (z.testBit 14 && (21845 : ℕ).testBit 14)) ||
        (z.testBit 16 && (43690 : ℕ).testBit 16)) = z.testBit 14
    simp only [show decide (1 ≤ 15) = true from rfl,
      show (21845 : ℕ).testBit 14 = true from rfl,
      show (43690 : ℕ).testBit 16 = false from rfl,
      Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.true_or,
      Bool.false_or, Bool.or_false, Bool.or_true]
  · change (Nat.testBit (((z &&& 13107) <<< 2) ||| ((z &&& 52428) >>> 2)) 0) = z.testBit 2
    rw [Nat.testBit_lor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    simp only [Nat.testBit_land]
    change ((decide (2 ≤ 0) && (z.testBit 0 && (13107 : ℕ).testBit 0)) ||
        (z.testBit 2 && (52428 : ℕ).testBit 2)) = z.testBit 2
    simp only [show decide (2 ≤ 0) = false from rfl,
      show (13107 : ℕ).testBit 0 = true from rfl,
      show (52428 : ℕ).testBit 2 = true from rfl,
      Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.true_or,
      Bool.false_or, Bool.or_false, Bool.or_true]
  · change (Nat.testBit (((z &&& 13107) <<< 2) ||| ((z &&& 52428) >>> 2)) 1) = z.testBit 3
    rw [Nat.testBit_lor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    simp only [Nat.testBit_land]
    change ((decide (2 ≤ 1) && (z.testBit 0 && (13107 : ℕ).testBit 0)) ||
        (z.testBit 3 && (52428 : ℕ).testBit 3)) = z.testBit 3
    simp only [show decide (2 ≤ 1) = false from rfl,
      show (13107 : ℕ).testBit 0 = true from rfl,
      show (52428 : ℕ).testBit 3 = true from rfl,
      Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.true_or,
      Bool.false_or, Bool.or_false, Bool.or_true]
  · change (Nat.testBit (((z &&& 13107) <<< 2) ||| ((z &&& 52428) >>> 2)) 2) = z.testBit 0
    rw [Nat.testBit_lor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    simp only [Nat.testBit_land]
    change ((decide (2 ≤ 2) && (z.testBit 0 && (13107 : ℕ).testBit 0)) ||
        (z.testBit 4 && (52428 : ℕ).testBit 4)) = z.testBit 0
    simp only [show decide (2 ≤ 2) = true from rfl,
      show (13107 : ℕ).testBit 0 = true from rfl,
      show (52428 : ℕ).testBit 4 = false from rfl,
      Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.true_or,
      Bool.false_or, Bool.or_false, Bool.or_true]
  · change (Nat.testBit (((z &&& 13107) <<< 2) ||| ((z &&& 52428) >>> 2)) 3) = z.testBit 1
    rw [Nat.testBit_lor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    simp only [Nat.testBit_land]
    change ((decide (2 ≤ 3) && (z.testBit 1 && (13107 : ℕ).testBit 1)) ||
        (z.testBit 5 && (52428 : ℕ).testBit 5)) = z.testBit 1
    simp only [show decide (2 ≤ 3) = true from rfl,
      show (13107 : ℕ).testBit 1 = true from rfl,
      show (52428 : ℕ).testBit 5 = false from rfl,
      Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.true_or,
      Bool.false_or, Bool.or_false, Bool.or_true]
  · change (Nat.testBit (((z &&& 13107) <<< 2) ||| ((z &&& 52428) >>> 2)) 4) = z.testBit 6
    rw [Nat.testBit_lor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    simp only [Nat.testBit_land]
    change ((decide (2 ≤ 4) && (z.testBit 2 && (13107 : ℕ).testBit 2)) ||
        (z.testBit 6 && (52428 : ℕ).testBit 6)) = z.testBit 6
    simp only [show decide (2 ≤ 4) = true from rfl,
      show (13107 : ℕ).testBit 2 = false from rfl,
      show (52428 : ℕ).testBit 6 = true from rfl,
      Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.true_or,
      Bool.false_or, Bool.or_false, Bool.or_true]
  · change (Nat.testBit (((z &&& 13107) <<< 2) ||| ((z &&& 52428) >>> 2)) 5) = z.testBit 7
    rw [Nat.testBit_lor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    simp only [Nat.testBit_land]
    change ((decide (2 ≤ 5) && (z.testBit 3 && (13107 : ℕ).testBit 3)) ||
        (z.testBit 7 && (52428 : ℕ).testBit 7)) = z.testBit 7
    simp only [show decide (2 ≤ 5) = true from rfl,
      show (13107 : ℕ).testBit 3 = false from rfl,
      show (52428 : ℕ).testBit 7 = true from rfl,
      Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.true_or,
      Bool.false_or, Bool.or_false, Bool.or_true]
  · change (Nat.testBit (((z &&& 13107) <<< 2) ||| ((z &&& 52428) >>> 2)) 6) = z.testBit 4
    rw [Nat.testBit_lor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    simp only [Nat.testBit_land]
    change ((decide (2 ≤ 6) && (z.testBit 4 && (13107 : ℕ).testBit 4)) ||
        (z.testBit 8 && (52428 : ℕ).testBit 8)) = z.testBit 4
    simp only [show decide (2 ≤ 6) = true from rfl,
      show (13107 : ℕ).testBit 4 = true from rfl,
      show (52428 : ℕ).testBit 8 = false from rfl,
      Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.true_or,
      Bool.false_or, Bool.or_false, Bool.or_true]
  · change (Nat.testBit (((z &&& 13107) <<< 2) ||| ((z &&& 52428) >>> 2)) 7) = z.testBit 5
    rw [Nat.testBit_lor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    simp only [Nat.testBit_land]
    change ((decide (2 ≤ 7) && (z.testBit 5 && (13107 : ℕ).testBit 5)) ||
        (z.testBit 9 && (52428 : ℕ).testBit 9)) = z.testBit 5
    simp only [show decide (2 ≤ 7) = true from rfl,
      show (13107 : ℕ).testBit 5 = true from rfl,
      show (52428 : ℕ).testBit 9 = false from rfl,
      Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.true_or,
      Bool.false_or, Bool.or_false, Bool.or_true]
  · change (Nat.testBit (((z &&& 13107) <<< 2) ||| ((z &&& 52428) >>> 2)) 8) = z.testBit 10
    rw [Nat.testBit_lor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    simp only [Nat.testBit_land]
    change ((decide (2 ≤ 8) && (z.testBit 6 && (13107 : ℕ).testBit 6)) ||
        (z.testBit 10 && (52428 : ℕ).testBit 10)) = z.testBit 10
    simp only [show decide (2 ≤ 8) = true from rfl,
      show (13107 : ℕ).testBit 6 = false from rfl,
      show (52428 : ℕ).testBit 10 = true from rfl,
      Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.true_or,
      Bool.false_or, Bool.or_false, Bool.or_true]
  · change (Nat.testBit (((z &&& 13107) <<< 2) ||| ((z &&& 52428) >>> 2)) 9) = z.testBit 11
    rw [Nat.testBit_lor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    simp only [Nat.testBit_land]
    change ((decide (2 ≤ 9) && (z.testBit 7 && (13107 : ℕ).testBit 7)) ||
        (z.testBit 11 && (52428 : ℕ).testBit 11)) = z.testBit 11
    simp only [show decide (2 ≤ 9) = true from rfl,
      show (13107 : ℕ).testBit 7 = false from rfl,
      show (52428 : ℕ).testBit 11 = true from rfl,
      Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.true_or,
      Bool.false_or, Bool.or_false, Bool.or_true]
  · change (Nat.testBit (((z &&& 13107) <<< 2) ||| ((z &&& 52428) >>> 2)) 10) = z.testBit 8
    rw [Nat.testBit_lor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    simp only [Nat.testBit_land]
    change ((decide (2 ≤ 10) && (z.testBit 8 && (13107 : ℕ).testBit 8)) ||
        (z.testBit 12 && (52428 : ℕ).testBit 12)) = z.testBit 8
    simp only [show decide (2 ≤ 10) = true from rfl,
      show (13107 : ℕ).testBit 8 = true from rfl,
      show (52428 : ℕ).testBit 12 = false from rfl,
      Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.true_or,
      Bool.false_or, Bool.or_false, Bool.or_true]
  · change (Nat.testBit (((z &&& 13107) <<< 2) ||| ((z &&& 52428) >>> 2)) 11) = z.testBit 9
    rw [Nat.testBit_lor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    simp only [Nat.testBit_land]
    change ((decide (2 ≤ 11) && (z.testBit 9 && (13107 : ℕ).testBit 9)) ||
        (z.testBit 13 && (52428 : ℕ).testBit 13)) = z.testBit 9
    simp only [show decide (2 ≤ 11) = true from rfl,
      show (13107 : ℕ).testBit 9 = true from rfl,
      show (52428 : ℕ).testBit 13 = false from rfl,
      Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.true_or,
      Bool.false_or, Bool.or_false, Bool.or_true]
  · change (Nat.testBit (((z &&& 13107) <<< 2) ||| ((z &&& 52428) >>> 2)) 12) = z.testBit 14
    rw [Nat.testBit_lor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    simp only [Nat.testBit_land]
    change ((decide (2 ≤ 12) && (z.testBit 10 && (13107 : ℕ).testBit 10)) ||
        (z.testBit 14 && (52428 : ℕ).testBit 14)) = z.testBit 14
    simp only [show decide (2 ≤ 12) = true from rfl,
      show (13107 : ℕ).testBit 10 = false from rfl,
      show (52428 : ℕ).testBit 14 = true from rfl,
      Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.true_or,
      Bool.false_or, Bool.or_false, Bool.or_true]
  · change (Nat.testBit (((z &&& 13107) <<< 2) ||| ((z &&& 52428) >>> 2)) 13) = z.testBit 15
    rw [Nat.testBit_lor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    simp only [Nat.testBit_land]
    change ((decide (2 ≤ 13) && (z.testBit 11 && (13107 : ℕ).testBit 11)) ||
        (z.testBit 15 && (52428 : ℕ).testBit 15)) = z.testBit 15
    simp only [show decide (2 ≤ 13) = true from rfl,
      show (13107 : ℕ).testBit 11 = false from rfl,
      show (52428 : ℕ).testBit 15 = true from rfl,
      Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.true_or,
      Bool.false_or, Bool.or_false, Bool.or_true]
  · change (Nat.testBit (((z &&& 13107) <<< 2) ||| ((z &&& 52428) >>> 2)) 14) = z.testBit 12
    rw [Nat.testBit_lor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    simp only [Nat.testBit_land]
    change ((decide (2 ≤ 14) && (z.testBit 12 && (13107 : ℕ).testBit 12)) ||
        (z.testBit 16 && (52428 : ℕ).testBit 16)) = z.testBit 12
    simp only [show decide (2 ≤ 14) = true from rfl,
      show (13107 : ℕ).testBit 12 = true from rfl,
      show (52428 : ℕ).testBit 16 = false from rfl,
      Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.true_or,
      Bool.false_or, Bool.or_false, Bool.or_true]
  · change (Nat.testBit (((z &&& 13107) <<< 2) ||| ((z &&& 52428) >>> 2)) 15) = z.testBit 13
    rw [Nat.testBit_lor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    simp only [Nat.testBit_land]
    change ((decide (2 ≤ 15) && (z.testBit 13 && (13107 : ℕ).testBit 13)) ||
        (z.testBit 17 && (52428 : ℕ).testBit 17)) = z.testBit 13
    simp only [show decide (2 ≤ 15) = true from rfl,
      show (13107 : ℕ).testBit 13 = true from rfl,
      show (52428 : ℕ).testBit 17 = false from rfl,
      Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.true_or,
      Bool.false_or, Bool.or_false, Bool.or_true]
  · change (Nat.testBit (((z &&& 3855) <<< 4) ||| ((z &&& 61680) >>> 4)) 0) = z.testBit 4
    rw [Nat.testBit_lor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    simp only [Nat.testBit_land]
    change ((decide (4 ≤ 0) && (z.testBit 0 && (3855 : ℕ).testBit 0)) ||
        (z.testBit 4 && (61680 : ℕ).testBit 4)) = z.testBit 4
    simp only [show decide (4 ≤ 0) = false from rfl,
      show (3855 : ℕ).testBit 0 = true from rfl,
      show (61680 : ℕ).testBit 4 = true from rfl,
      Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.true_or,
      Bool.false_or, Bool.or_false, Bool.or_true]
  · change (Nat.testBit (((z &&& 3855) <<< 4) ||| ((z &&& 61680) >>> 4)) 1) = z.testBit 5
    rw [Nat.testBit_lor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    simp only [Nat.testBit_land]
    change ((decide (4 ≤ 1) && (z.testBit 0 && (3855 : ℕ).testBit 0)) ||
        (z.testBit 5 && (61680 : ℕ).testBit 5)) = z.testBit 5
    simp only [show decide (4 ≤ 1) = false from rfl,
      show (3855 : ℕ).testBit 0 = true from rfl,
      show (61680 : ℕ).testBit 5 = true from rfl,
      Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.true_or,
      Bool.false_or, Bool.or_false, Bool.or_true]
  · change (Nat.testBit (((z &&& 3855) <<< 4) ||| ((z &&& 61680) >>> 4)) 2) = z.testBit 6
    rw [Nat.testBit_lor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    simp only [Nat.testBit_land]
    change ((decide (4 ≤ 2) && (z.testBit 0 && (3855 : ℕ).testBit 0)) ||
        (z.testBit 6 && (61680 : ℕ).testBit 6)) = z.testBit 6
    simp only [show decide (4 ≤ 2) = false from rfl,
      show (3855 : ℕ).testBit 0 = true from rfl,
      show (61680 : ℕ).testBit 6 = true from rfl,
      Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.true_or,
      Bool.false_or, Bool.or_false, Bool.or_true]
  · change (Nat.testBit (((z &&& 3855) <<< 4) ||| ((z &&& 61680) >>> 4)) 3) = z.testBit 7
    rw [Nat.testBit_lor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    simp only [Nat.testBit_land]
    change ((decide (4 ≤ 3) && (z.testBit 0 && (3855 : ℕ).testBit 0)) ||
        (z.testBit 7 && (61680 : ℕ).testBit 7)) = z.testBit 7
    simp only [show decide (4 ≤ 3) = false from rfl,
      show (3855 : ℕ).testBit 0 = true from rfl,
      show (61680 : ℕ).testBit 7 = true from rfl,
      Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.true_or,
      Bool.false_or, Bool.or_false, Bool.or_true]
  · change (Nat.testBit (((z &&& 3855) <<< 4) ||| ((z &&& 61680) >>> 4)) 4) = z.testBit 0
    rw [Nat.testBit_lor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    simp only [Nat.testBit_land]
    change ((decide (4 ≤ 4) && (z.testBit 0 && (3855 : ℕ).testBit 0)) ||
        (z.testBit 8 && (61680 : ℕ).testBit 8)) = z.testBit 0
    simp only [show decide (4 ≤ 4) = true from rfl,
      show (3855 : ℕ).testBit 0 = true from rfl,
      show (61680 : ℕ).testBit 8 = false from rfl,
      Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.true_or,
      Bool.false_or, Bool.or_false, Bool.or_true]
  · change (Nat.testBit (((z &&& 3855) <<< 4) ||| ((z &&& 61680) >>> 4)) 5) = z.testBit 1
    rw [Nat.testBit_lor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    simp only [Nat.testBit_land]
    change ((decide (4 ≤ 5) && (z.testBit 1 && (3855 : ℕ).testBit 1)) ||
        (z.testBit 9 && (61680 : ℕ).testBit 9)) = z.testBit 1
    simp only [show decide (4 ≤ 5) = true from rfl,
      show (3855 : ℕ).testBit 1 = true from rfl,
      show (61680 : ℕ).testBit 9 = false from rfl,
      Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.true_or,
      Bool.false_or, Bool.or_false, Bool.or_true]
  · change (Nat.testBit (((z &&& 3855) <<< 4) ||| ((z &&& 61680) >>> 4)) 6) = z.testBit 2
    rw [Nat.testBit_lor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    simp only [Nat.testBit_land]
    change ((decide (4 ≤ 6) && (z.testBit 2 && (3855 : ℕ).testBit 2)) ||
        (z.testBit 10 && (61680 : ℕ).testBit 10)) = z.testBit 2
    simp only [show decide (4 ≤ 6) = true from rfl,
      show (3855 : ℕ).testBit 2 = true from rfl,
      show (61680 : ℕ).testBit 10 = false from rfl,
      Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.true_or,
      Bool.false_or, Bool.or_false, Bool.or_true]
  · change (Nat.testBit (((z &&& 3855) <<< 4) ||| ((z &&& 61680) >>> 4)) 7) = z.testBit 3
    rw [Nat.testBit_lor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    simp only [Nat.testBit_land]
    change ((decide (4 ≤ 7) && (z.testBit 3 && (3855 : ℕ).testBit 3)) ||
        (z.testBit 11 && (61680 : ℕ).testBit 11)) = z.testBit 3
    simp only [show decide (4 ≤ 7) = true from rfl,
      show (3855 : ℕ).testBit 3 = true from rfl,
      show (61680 : ℕ).testBit 11 = false from rfl,
      Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.true_or,
      Bool.false_or, Bool.or_false, Bool.or_true]
  · change (Nat.testBit (((z &&& 3855) <<< 4) ||| ((z &&& 61680) >>> 4)) 8) = z.testBit 12
    rw [Nat.testBit_lor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    simp only [Nat.testBit_land]
    change ((decide (4 ≤ 8) && (z.testBit 4 && (3855 : ℕ).testBit 4)) ||
        (z.testBit 12 && (61680 : ℕ).testBit 12)) = z.testBit 12
    simp only [show decide (4 ≤ 8) = true from rfl,
      show (3855 : ℕ).testBit 4 = false from rfl,
      show (61680 : ℕ).testBit 12 = true from rfl,
      Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.true_or,
      Bool.false_or, Bool.or_false, Bool.or_true]
  · change (Nat.testBit (((z &&& 3855) <<< 4) ||| ((z &&& 61680) >>> 4)) 9) = z.testBit 13
    rw [Nat.testBit_lor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    simp only [Nat.testBit_land]
    change ((decide (4 ≤ 9) && (z.testBit 5 && (3855 : ℕ).testBit 5)) ||
        (z.testBit 13 && (61680 : ℕ).testBit 13)) = z.testBit 13
    simp only [show decide (4 ≤ 9) = true from rfl,
      show (3855 : ℕ).testBit 5 = false from rfl,
      show (61680 : ℕ).testBit 13 = true from rfl,
      Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.true_or,
      Bool.false_or, Bool.or_false, Bool.or_true]
  · change (Nat.testBit (((z &&& 3855) <<< 4) ||| ((z &&& 61680) >>> 4)) 10) = z.testBit 14
    rw [Nat.testBit_lor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    simp only [Nat.testBit_land]
    change ((decide (4 ≤ 10) && (z.testBit 6 && (3855 : ℕ).testBit 6)) ||
        (z.testBit 14 && (61680 : ℕ).testBit 14)) = z.testBit 14
    simp only [show decide (4 ≤ 10) = true from rfl,
      show (3855 : ℕ).testBit 6 = false from rfl,
      show (61680 : ℕ).testBit 14 = true from rfl,
      Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.true_or,
      Bool.false_or, Bool.or_false, Bool.or_true]
  · change (Nat.testBit (((z &&& 3855) <<< 4) ||| ((z &&& 61680) >>> 4)) 11) = z.testBit 15
    rw [Nat.testBit_lor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    simp only [Nat.testBit_land]
    change ((decide (4 ≤ 11) && (z.testBit 7 && (3855 : ℕ).testBit 7)) ||
        (z.testBit 15 && (61680 : ℕ).testBit 15)) = z.testBit 15
    simp only [show decide (4 ≤ 11) = true from rfl,
      show (3855 : ℕ).testBit 7 = false from rfl,
      show (61680 : ℕ).testBit 15 = true from rfl,
      Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.true_or,
      Bool.false_or, Bool.or_false, Bool.or_true]
  · change (Nat.testBit (((z &&& 3855) <<< 4) ||| ((z &&& 61680) >>> 4)) 12) = z.testBit 8
    rw [Nat.testBit_lor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    simp only [Nat.testBit_land]
    change ((decide (4 ≤ 12) && (z.testBit 8 && (3855 : ℕ).testBit 8)) ||
        (z.testBit 16 && (61680 : ℕ).testBit 16)) = z.testBit 8
    simp only [show decide (4 ≤ 12) = true from rfl,
      show (3855 : ℕ).testBit 8 = true from rfl,
      show (61680 : ℕ).testBit 16 = false from rfl,
      Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.true_or,
      Bool.false_or, Bool.or_false, Bool.or_true]
  · change (Nat.testBit (((z &&& 3855) <<< 4) ||| ((z &&& 61680) >>> 4)) 13) = z.testBit 9
    rw [Nat.testBit_lor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    simp only [Nat.testBit_land]
    change ((decide (4 ≤ 13) && (z.testBit 9 && (3855 : ℕ).testBit 9)) ||
        (z.testBit 17 && (61680 : ℕ).testBit 17)) = z.testBit 9
    simp only [show decide (4 ≤ 13) = true from rfl,
      show (3855 : ℕ).testBit 9 = true from rfl,
      show (61680 : ℕ).testBit 17 = false from rfl,
      Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.true_or,
      Bool.false_or, Bool.or_false, Bool.or_true]
  · change (Nat.testBit (((z &&& 3855) <<< 4) ||| ((z &&& 61680) >>> 4)) 14) = z.testBit 10
    rw [Nat.testBit_lor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    simp only [Nat.testBit_land]
    change ((decide (4 ≤ 14) && (z.testBit 10 && (3855 : ℕ).testBit 10)) ||
        (z.testBit 18 && (61680 : ℕ).testBit 18)) = z.testBit 10
    simp only [show decide (4 ≤ 14) = true from rfl,
      show (3855 : ℕ).testBit 10 = true from rfl,
      show (61680 : ℕ).testBit 18 = false from rfl,
      Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.true_or,
      Bool.false_or, Bool.or_false, Bool.or_true]
  · change (Nat.testBit (((z &&& 3855) <<< 4) ||| ((z &&& 61680) >>> 4)) 15) = z.testBit 11
    rw [Nat.testBit_lor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    simp only [Nat.testBit_land]
    change ((decide (4 ≤ 15) && (z.testBit 11 && (3855 : ℕ).testBit 11)) ||
        (z.testBit 19 && (61680 : ℕ).testBit 19)) = z.testBit 11
    simp only [show decide (4 ≤ 15) = true from rfl,
      show (3855 : ℕ).testBit 11 = true from rfl,
      show (61680 : ℕ).testBit 19 = false from rfl,
      Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.true_or,
      Bool.false_or, Bool.or_false, Bool.or_true]
  · change (Nat.testBit (((z &&& 255) <<< 8) ||| ((z &&& 65280) >>> 8)) 0) = z.testBit 8
    rw [Nat.testBit_lor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    simp only [Nat.testBit_land]
    change ((decide (8 ≤ 0) && (z.testBit 0 && (255 : ℕ).testBit 0)) ||
        (z.testBit 8 && (65280 : ℕ).testBit 8)) = z.testBit 8
    simp only [show decide (8 ≤ 0) = false from rfl,
      show (255 : ℕ).testBit 0 = true from rfl,
      show (65280 : ℕ).testBit 8 = true from rfl,
      Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.true_or,
      Bool.false_or, Bool.or_false, Bool.or_true]
  · change (Nat.testBit (((z &&& 255) <<< 8) ||| ((z &&& 65280) >>> 8)) 1) = z.testBit 9
    rw [Nat.testBit_lor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    simp only [Nat.testBit_land]
    change ((decide (8 ≤ 1) && (z.testBit 0 && (255 : ℕ).testBit 0)) ||
        (z.testBit 9 && (65280 : ℕ).testBit 9)) = z.testBit 9
    simp only [show decide (8 ≤ 1) = false from rfl,
      show (255 : ℕ).testBit 0 = true from rfl,
      show (65280 : ℕ).testBit 9 = true from rfl,
      Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.true_or,
      Bool.false_or, Bool.or_false, Bool.or_true]
  · change (Nat.testBit (((z &&& 255) <<< 8) ||| ((z &&& 65280) >>> 8)) 2) = z.testBit 10
    rw [Nat.testBit_lor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    simp only [Nat.testBit_land]
    change ((decide (8 ≤ 2) && (z.testBit 0 && (255 : ℕ).testBit 0)) ||
        (z.testBit 10 && (65280 : ℕ).testBit 10)) = z.testBit 10
    simp only [show decide (8 ≤ 2) = false from rfl,
      show (255 : ℕ).testBit 0 = true from rfl,
      show (65280 : ℕ).testBit 10 = true from rfl,
      Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.true_or,
      Bool.false_or, Bool.or_false, Bool.or_true]
  · change (Nat.testBit (((z &&& 255) <<< 8) ||| ((z &&& 65280) >>> 8)) 3) = z.testBit 11
    rw [Nat.testBit_lor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    simp only [Nat.testBit_land]
    change ((decide (8 ≤ 3) && (z.testBit 0 && (255 : ℕ).testBit 0)) ||
        (z.testBit 11 && (65280 : ℕ).testBit 11)) = z.testBit 11
    simp only [show decide (8 ≤ 3) = false from rfl,
      show (255 : ℕ).testBit 0 = true from rfl,
      show (65280 : ℕ).testBit 11 = true from rfl,
      Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.true_or,
      Bool.false_or, Bool.or_false, Bool.or_true]
  · change (Nat.testBit (((z &&& 255) <<< 8) ||| ((z &&& 65280) >>> 8)) 4) = z.testBit 12
    rw [Nat.testBit_lor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    simp only [Nat.testBit_land]
    change ((decide (8 ≤ 4) && (z.testBit 0 && (255 : ℕ).testBit 0)) ||
        (z.testBit 12 && (65280 : ℕ).testBit 12)) = z.testBit 12
    simp only [show decide (8 ≤ 4) = false from rfl,
      show (255 : ℕ).testBit 0 = true from rfl,
      show (65280 : ℕ).testBit 12 = true from rfl,
      Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.true_or,
      Bool.false_or, Bool.or_false, Bool.or_true]
  · change (Nat.testBit (((z &&& 255) <<< 8) ||| ((z &&& 65280) >>> 8)) 5) = z.testBit 13
    rw [Nat.testBit_lor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    simp only [Nat.testBit_land]
    change ((decide (8 ≤ 5) && (z.testBit 0 && (255 : ℕ).testBit 0)) ||
        (z.testBit 13 && (65280 : ℕ).testBit 13)) = z.testBit 13
    simp only [show decide (8 ≤ 5) = false from rfl,
      show (255 : ℕ).testBit 0 = true from rfl,
      show (65280 : ℕ).testBit 13 = true from rfl,
      Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.true_or,
      Bool.false_or, Bool.or_false, Bool.or_true]
  · change (Nat.testBit (((z &&& 255) <<< 8) ||| ((z &&& 65280) >>> 8)) 6) = z.testBit 14
    rw [Nat.testBit_lor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    simp only [Nat.testBit_land]
    change ((decide (8 ≤ 6) && (z.testBit 0 && (255 : ℕ).testBit 0)) ||
        (z.testBit 14 && (65280 : ℕ).testBit 14)) = z.testBit 14
    simp only [show decide (8 ≤ 6) = false from rfl,
      show (255 : ℕ).testBit 0 = true from rfl,
      show (65280 : ℕ).testBit 14 = true from rfl,
      Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.true_or,
      Bool.false_or, Bool.or_false, Bool.or_true]
  · change (Nat.testBit (((z &&& 255) <<< 8) ||| ((z &&& 65280) >>> 8)) 7) = z.testBit 15
    rw [Nat.testBit_lor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    simp only [Nat.testBit_land]
    change ((decide (8 ≤ 7) && (z.testBit 0 && (255 : ℕ).testBit 0)) ||
        (z.testBit 15 && (65280 : ℕ).testBit 15)) = z.testBit 15
    simp only [show decide (8 ≤ 7) = false from rfl,
      show (255 : ℕ).testBit 0 = true from rfl,
      show (65280 : ℕ).testBit 15 = true from rfl,
      Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.true_or,
      Bool.false_or, Bool.or_false, Bool.or_true]
  · change (Nat.testBit (((z &&& 255) <<< 8) ||| ((z &&& 65280) >>> 8)) 8) = z.testBit 0
    rw [Nat.testBit_lor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    simp only [Nat.testBit_land]
    change ((decide (8 ≤ 8) && (z.testBit 0 && (255 : ℕ).testBit 0)) ||
        (z.testBit 16 && (65280 : ℕ).testBit 16)) = z.testBit 0
    simp only [show decide (8 ≤ 8) = true from rfl,
      show (255 : ℕ).testBit 0 = true from rfl,
      show (65280 : ℕ).testBit 16 = false from rfl,
      Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.true_or,
      Bool.false_or, Bool.or_false, Bool.or_true]
  · change (Nat.testBit (((z &&& 255) <<< 8) ||| ((z &&& 65280) >>> 8)) 9) = z.testBit 1
    rw [Nat.testBit_lor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    simp only [Nat.testBit_land]
    change ((decide (8 ≤ 9) && (z.testBit 1 && (255 : ℕ).testBit 1)) ||
        (z.testBit 17 && (65280 : ℕ).testBit 17)) = z.testBit 1
    simp only [show decide (8 ≤ 9) = true from rfl,
      show (255 : ℕ).testBit 1 = true from rfl,
      show (65280 : ℕ).testBit 17 = false from rfl,
      Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.true_or,
      Bool.false_or, Bool.or_false, Bool.or_true]
  · change (Nat.testBit (((z &&& 255) <<< 8) ||| ((z &&& 65280) >>> 8)) 10) = z.testBit 2
    rw [Nat.testBit_lor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    simp only [Nat.testBit_land]
    change ((decide (8 ≤ 10) && (z.testBit 2 && (255 : ℕ).testBit 2)) ||
        (z.testBit 18 && (65280 : ℕ).testBit 18)) = z.testBit 2
    simp only [show decide (8 ≤ 10) = true from rfl,
      show (255 : ℕ).testBit 2 = true from rfl,
      show (65280 : ℕ).testBit 18 = false from rfl,
      Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.true_or,
      Bool.false_or, Bool.or_false, Bool.or_true]
  · change (Nat.testBit (((z &&& 255) <<< 8) ||| ((z &&& 65280) >>> 8)) 11) = z.testBit 3
    rw [Nat.testBit_lor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    simp only [Nat.testBit_land]
    change ((decide (8 ≤ 11) && (z.testBit 3 && (255 : ℕ).testBit 3)) ||
        (z.testBit 19 && (65280 : ℕ).testBit 19)) = z.testBit 3
    simp only [show decide (8 ≤ 11) = true from rfl,
      show (255 : ℕ).testBit 3 = true from rfl,
      show (65280 : ℕ).testBit 19 = false from rfl,
      Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.true_or,
      Bool.false_or, Bool.or_false, Bool.or_true]
  · change (Nat.testBit (((z &&& 255) <<< 8) ||| ((z &&& 65280) >>> 8)) 12) = z.testBit 4
    rw [Nat.testBit_lor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    simp only [Nat.testBit_land]
    change ((decide (8 ≤ 12) && (z.testBit 4 && (255 : ℕ).testBit 4)) ||
        (z.testBit 20 && (65280 : ℕ).testBit 20)) = z.testBit 4
    simp only [show decide (8 ≤ 12) = true from rfl,
      show (255 : ℕ).testBit 4 = true from rfl,
      show (65280 : ℕ).testBit 20 = false from rfl,
      Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.true_or,
      Bool.false_or, Bool.or_false, Bool.or_true]
  · change (Nat.testBit (((z &&& 255) <<< 8) ||| ((z &&& 65280) >>> 8)) 13) = z.testBit 5
    rw [Nat.testBit_lor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    simp only [Nat.testBit_land]
    change ((decide (8 ≤ 13) && (z.testBit 5 && (255 : ℕ).testBit 5)) ||
        (z.testBit 21 && (65280 : ℕ).testBit 21)) = z.testBit 5
    simp only [show decide (8 ≤ 13) = true from rfl,
      show (255 : ℕ).testBit 5 = true from rfl,
      show (65280 : ℕ).testBit 21 = false from rfl,
      Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.true_or,
      Bool.false_or, Bool.or_false, Bool.or_true]
  · change (Nat.testBit (((z &&& 255) <<< 8) ||| ((z &&& 65280) >>> 8)) 14) = z.testBit 6
    rw [Nat.testBit_lor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    simp only [Nat.testBit_land]
    change ((decide (8 ≤ 14) && (z.testBit 6 && (255 : ℕ).testBit 6)) ||
        (z.testBit 22 && (65280 : ℕ).testBit 22)) = z.testBit 6
    simp only [show decide (8 ≤ 14) = true from rfl,
      show (255 : ℕ).testBit 6 = true from rfl,
      show (65280 : ℕ).testBit 22 = false from rfl,
      Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.true_or,
      Bool.false_or, Bool.or_false, Bool.or_true]
  · change (Nat.testBit (((z &&& 255) <<< 8) ||| ((z &&& 65280) >>> 8)) 15) = z.testBit 7
    rw [Nat.testBit_lor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    simp only [Nat.testBit_land]
    change ((decide (8 ≤ 15) && (z.testBit 7 && (255 : ℕ).testBit 7)) ||
        (z.testBit 23 && (65280 : ℕ).testBit 23)) = z.testBit 7
    simp only [show decide (8 ≤ 15) = true from rfl,
      show (255 : ℕ).testBit 7 = true from rfl,
      show (65280 : ℕ).testBit 23 = false from rfl,
      Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.true_or,
      Bool.false_or, Bool.or_false, Bool.or_true]

private def disagreements (z : ℕ) (i : Fin 4) := z ^^^ shifted z i

private def except (w : ℕ) : ℕ := w ^^^ 65535

/-- A bit is set precisely where the vertex has one neighbour across the cut. -/
def uniqueCutBits (z : ℕ) : ℕ :=
  let a := disagreements z 0
  let b := disagreements z 1
  let c := disagreements z 2
  let d := disagreements z 3
  (a &&& except b &&& except c &&& except d) |||
    (except a &&& b &&& except c &&& except d) |||
    (except a &&& except b &&& c &&& except d) |||
    (except a &&& except b &&& except c &&& d)

private theorem fullMask_bit (p : Mask) : (65535 : ℕ).testBit p.val = true := by
  fin_cases p <;> decide

theorem testBit_uniqueCutBits (z : ℕ) (p : Mask) :
    (uniqueCutBits z).testBit p.val = true ↔
      ((univ : Finset (Fin 4)).filter fun i =>
        z.testBit (maskFlip p i).val ≠ z.testBit p.val).card = 1 := by
  simp only [uniqueCutBits, Nat.testBit_lor, Nat.testBit_land, except, Nat.testBit_xor,
    fullMask_bit, disagreements, testBit_shifted]
  let f (i : Fin 4) := z.testBit (maskFlip p i).val
  change _ ↔ ((univ : Finset (Fin 4)).filter fun i => f i ≠ z.testBit p.val).card = 1
  have hr : ((univ : Finset (Fin 4)).filter fun i => f i ≠ z.testBit p.val).card =
      ∑ i : Fin 4, if f i ≠ z.testBit p.val then (1 : ℕ) else 0 := by
    symm
    exact Finset.sum_boole (R := ℕ) _ _
  rw [hr, Fin.sum_univ_four]
  have hf (i : Fin 4) : z.testBit (maskFlip p i).val = f i := rfl
  simp only [hf]
  cases z.testBit p.val <;> cases f 0 <;> cases f 1 <;> cases f 2 <;> cases f 3 <;> decide

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9UniqueCutWord
