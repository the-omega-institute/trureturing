/- GID: D5/S3/Geometry/Polygons/Roldan/FourPiece/DefectTwo/BoundsArea
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: none
   digest: A corner-counting formula for clipped axial rectangles. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Geometry.Polygons.Roldan.Lattice

/-! A corner-counting formula for clipped axial rectangles. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.Polygons.Roldan.FourPiece

open D5.S3.Geometry.Polygons.Roldan.Lattice
open private sum_difference_of_le from D5.S3.Geometry.Polygons.Roldan.Lattice

def cornerArea (q : ℤ) : ℤ := (max 0 q)^2

def rectanglePrefix (xlo xhi ylo yhi s : ℤ) : ℤ :=
  cornerArea (s-xlo-ylo) - cornerArea (s-xhi-ylo) -
    cornerArea (s-xlo-yhi) + cornerArea (s-xhi-yhi)

private theorem corner_step (q : ℤ) :
    cornerArea q - cornerArea (q-1) = max 0 (2*q-1) := by
  by_cases h : 1 ≤ q
  · rw [cornerArea, cornerArea, max_eq_right (by omega : 0 ≤ q),
      max_eq_right (by omega : 0 ≤ q-1), max_eq_right (by omega : 0 ≤ 2*q-1)]
    ring
  · simp [cornerArea, max_eq_left (by omega : q ≤ 0),
      max_eq_left (by omega : q-1 ≤ 0), max_eq_left (by omega : 2*q-1 ≤ 0)]

private theorem clipped_count (ylo yhi slo shi x : ℤ) (hy : ylo ≤ yhi) (hs : slo ≤ shi) :
    ((((Finset.Ico (max (2*ylo) (2*(slo-x)-1))
      (min (2*yhi) (2*(shi-x)-1))).card : ℕ) : ℤ)) =
      (max 0 (2*(shi-x-ylo)-1) - max 0 (2*(shi-x-yhi)-1)) -
      (max 0 (2*(slo-x-ylo)-1) - max 0 (2*(slo-x-yhi)-1)) := by
  rw [Int.card_Ico]
  simp only [Int.toNat_eq_max, max_def, min_def]; split_ifs <;> omega

/-- Exact whole-cell area of a rectangular box clipped by two diagonal levels. -/
theorem bounds_area_prefix (B : Bounds) (hx : B.xlo ≤ B.xhi)
    (hy : B.ylo ≤ B.yhi) (hs : B.slo ≤ B.shi) :
    B.area =
      rectanglePrefix B.xlo B.xhi B.ylo B.yhi B.shi -
      rectanglePrefix B.xlo B.xhi B.ylo B.yhi B.slo := by
  rw [Bounds.area_strips]
  let F := fun x : ℤ => -cornerArea (B.shi-x-B.ylo) + cornerArea (B.shi-x-B.yhi)
    + cornerArea (B.slo-x-B.ylo) - cornerArea (B.slo-x-B.yhi)
  have he : F B.xhi-F B.xlo =
      rectanglePrefix B.xlo B.xhi B.ylo B.yhi B.shi -
      rectanglePrefix B.xlo B.xhi B.ylo B.yhi B.slo := by
    simp only [F, rectanglePrefix]
    ring
  rw [← he, ← sum_difference_of_le F hx]
  apply Finset.sum_congr rfl
  intro x _
  rw [Bounds.stripLo, Bounds.stripHi, clipped_count _ _ _ _ _ hy hs]
  have replace (s y : ℤ) : s-(x+1)-y = s-x-y-1 := by ring
  simp only [F, replace, ← corner_step]
  ring

end D5.S3.Geometry.Polygons.Roldan.FourPiece
