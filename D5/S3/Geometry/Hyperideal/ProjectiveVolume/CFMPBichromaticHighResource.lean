/- GID: D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPBichromaticHighResource
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPBichromaticHighResource
   mirror-E: none(waiver:singleton-high-angle-resource)
   anchors: []
   utility: none
   digest: Exact actual two-label high-slot angle resources on an unbounded positive region. -/
import D5.S3.Geometry.Hyperideal.CFMPAnisotropicAngleCorners
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPBichromaticHighResource
open D5.S3.Geometry.Hyperideal.OriginalCosineDeterminantInterface
open D5.S3.Geometry.Hyperideal.CFMPAnisotropicAngleCorners

/-- Literal five-bit frame in order a,b,o,c,d; one chooses the high owner. -/
def pick (z : Fin 32) (k : ℕ) (x y : ℝ) : ℝ :=
  if z.val / 2^k % 2=1 then y else x

/-- Actual six-cosh packet read from the literal high/low bit pattern. -/
def actualN (x y : ℝ) (z : Fin 32) : ℝ :=
  N y (pick z 0 x y) (pick z 1 x y) (pick z 2 x y) (pick z 3 x y) (pick z 4 x y)

def actualD1 (x y : ℝ) (z : Fin 32) : ℝ :=
  D1 y (pick z 0 x y) (pick z 4 x y)

def actualD2 (x y : ℝ) (z : Fin 32) : ℝ :=
  D2 y (pick z 1 x y) (pick z 3 x y)

def actualRaw (x y : ℝ) (z : Fin 32) : ℝ :=
  rawCos y (pick z 0 x y) (pick z 1 x y) (pick z 2 x y) (pick z 3 x y) (pick z 4 x y)

private theorem pattern0 (u w : ℝ) (hu : 0<u) (hw : 0≤w) : actualN (1+u) (4*u+9+w) 0≤0 := by
  change N (4*u+9+w) (1+u) (1+u) (1+u) (1+u) (1+u)≤0
  apply neg_nonneg.mp
  unfold N
  ring_nf
  positivity

private theorem pattern1 (u w : ℝ) (hu : 0<u) (hw : 0≤w) : 9*actualN (1+u) (4*u+9+w) 1^2≤4*actualD1 (1+u) (4*u+9+w) 1*actualD2 (1+u) (4*u+9+w) 1 := by
  change 9*N (4*u+9+w) (4*u+9+w) (1+u) (1+u) (1+u) (1+u)^2≤4*D1 (4*u+9+w) (4*u+9+w) (1+u)*D2 (4*u+9+w) (1+u) (1+u)
  apply sub_nonneg.mp
  unfold N D1 D2
  ring_nf
  positivity

private theorem pattern2 (u w : ℝ) (hu : 0<u) (hw : 0≤w) : 9*actualN (1+u) (4*u+9+w) 2^2≤4*actualD1 (1+u) (4*u+9+w) 2*actualD2 (1+u) (4*u+9+w) 2 := by
  change 9*N (4*u+9+w) (1+u) (4*u+9+w) (1+u) (1+u) (1+u)^2≤4*D1 (4*u+9+w) (1+u) (1+u)*D2 (4*u+9+w) (4*u+9+w) (1+u)
  apply sub_nonneg.mp
  unfold N D1 D2
  ring_nf
  positivity

private theorem pattern3 (u w : ℝ) (hu : 0<u) (hw : 0≤w) : 9*actualN (1+u) (4*u+9+w) 3^2≤4*actualD1 (1+u) (4*u+9+w) 3*actualD2 (1+u) (4*u+9+w) 3 := by
  change 9*N (4*u+9+w) (4*u+9+w) (4*u+9+w) (1+u) (1+u) (1+u)^2≤4*D1 (4*u+9+w) (4*u+9+w) (1+u)*D2 (4*u+9+w) (4*u+9+w) (1+u)
  apply sub_nonneg.mp
  unfold N D1 D2
  ring_nf
  positivity

private theorem pattern4 (u w : ℝ) (hu : 0<u) (hw : 0≤w) : actualN (1+u) (4*u+9+w) 4≤0 := by
  change N (4*u+9+w) (1+u) (1+u) (4*u+9+w) (1+u) (1+u)≤0
  apply neg_nonneg.mp
  unfold N
  ring_nf
  positivity

private theorem pattern5 (u w : ℝ) (hu : 0<u) (hw : 0≤w) : actualN (1+u) (4*u+9+w) 5≤0 := by
  change N (4*u+9+w) (4*u+9+w) (1+u) (4*u+9+w) (1+u) (1+u)≤0
  apply neg_nonneg.mp
  unfold N
  ring_nf
  positivity

private theorem pattern6 (u w : ℝ) (hu : 0<u) (hw : 0≤w) : actualN (1+u) (4*u+9+w) 6≤0 := by
  change N (4*u+9+w) (1+u) (4*u+9+w) (4*u+9+w) (1+u) (1+u)≤0
  apply neg_nonneg.mp
  unfold N
  ring_nf
  positivity

private theorem pattern7 (u w : ℝ) (hu : 0<u) (hw : 0≤w) : actualN (1+u) (4*u+9+w) 7≤0 := by
  change N (4*u+9+w) (4*u+9+w) (4*u+9+w) (4*u+9+w) (1+u) (1+u)≤0
  apply neg_nonneg.mp
  unfold N
  ring_nf
  positivity

private theorem pattern8 (u w : ℝ) (hu : 0<u) (hw : 0≤w) : 9*actualN (1+u) (4*u+9+w) 8^2≤4*actualD1 (1+u) (4*u+9+w) 8*actualD2 (1+u) (4*u+9+w) 8 := by
  change 9*N (4*u+9+w) (1+u) (1+u) (1+u) (4*u+9+w) (1+u)^2≤4*D1 (4*u+9+w) (1+u) (1+u)*D2 (4*u+9+w) (1+u) (4*u+9+w)
  apply sub_nonneg.mp
  unfold N D1 D2
  ring_nf
  positivity

private theorem pattern9 (u w : ℝ) (hu : 0<u) (hw : 0≤w) : 0≤actualN (1+u) (4*u+9+w) 9 ∧ actualD1 (1+u) (4*u+9+w) 9*actualD2 (1+u) (4*u+9+w) 9≤actualN (1+u) (4*u+9+w) 9^2 := by
  change 0≤N (4*u+9+w) (4*u+9+w) (1+u) (1+u) (4*u+9+w) (1+u) ∧ D1 (4*u+9+w) (4*u+9+w) (1+u)*D2 (4*u+9+w) (1+u) (4*u+9+w)≤N (4*u+9+w) (4*u+9+w) (1+u) (1+u) (4*u+9+w) (1+u)^2
  constructor
  · unfold N
    ring_nf
    positivity
  · apply sub_nonneg.mp
    unfold N D1 D2
    ring_nf
    positivity

private theorem pattern10 (u w : ℝ) (hu : 0<u) (hw : 0≤w) : 9*actualN (1+u) (4*u+9+w) 10^2≤4*actualD1 (1+u) (4*u+9+w) 10*actualD2 (1+u) (4*u+9+w) 10 := by
  change 9*N (4*u+9+w) (1+u) (4*u+9+w) (1+u) (4*u+9+w) (1+u)^2≤4*D1 (4*u+9+w) (1+u) (1+u)*D2 (4*u+9+w) (4*u+9+w) (4*u+9+w)
  apply sub_nonneg.mp
  unfold N D1 D2
  ring_nf
  positivity

private theorem pattern11 (u w : ℝ) (hu : 0<u) (hw : 0≤w) : 0≤actualN (1+u) (4*u+9+w) 11 ∧ actualD1 (1+u) (4*u+9+w) 11*actualD2 (1+u) (4*u+9+w) 11≤actualN (1+u) (4*u+9+w) 11^2 := by
  change 0≤N (4*u+9+w) (4*u+9+w) (4*u+9+w) (1+u) (4*u+9+w) (1+u) ∧ D1 (4*u+9+w) (4*u+9+w) (1+u)*D2 (4*u+9+w) (4*u+9+w) (4*u+9+w)≤N (4*u+9+w) (4*u+9+w) (4*u+9+w) (1+u) (4*u+9+w) (1+u)^2
  constructor
  · unfold N
    ring_nf
    positivity
  · apply sub_nonneg.mp
    unfold N D1 D2
    ring_nf
    positivity

private theorem pattern12 (u w : ℝ) (hu : 0<u) (hw : 0≤w) : actualN (1+u) (4*u+9+w) 12≤0 := by
  change N (4*u+9+w) (1+u) (1+u) (4*u+9+w) (4*u+9+w) (1+u)≤0
  apply neg_nonneg.mp
  unfold N
  ring_nf
  positivity

private theorem pattern13 (u w : ℝ) (hu : 0<u) (hw : 0≤w) : 9*actualN (1+u) (4*u+9+w) 13^2≤4*actualD1 (1+u) (4*u+9+w) 13*actualD2 (1+u) (4*u+9+w) 13 := by
  change 9*N (4*u+9+w) (4*u+9+w) (1+u) (4*u+9+w) (4*u+9+w) (1+u)^2≤4*D1 (4*u+9+w) (4*u+9+w) (1+u)*D2 (4*u+9+w) (1+u) (4*u+9+w)
  apply sub_nonneg.mp
  unfold N D1 D2
  ring_nf
  positivity

private theorem pattern14 (u w : ℝ) (hu : 0<u) (hw : 0≤w) : actualN (1+u) (4*u+9+w) 14≤0 := by
  change N (4*u+9+w) (1+u) (4*u+9+w) (4*u+9+w) (4*u+9+w) (1+u)≤0
  apply neg_nonneg.mp
  unfold N
  ring_nf
  positivity

private theorem pattern15 (u w : ℝ) (hu : 0<u) (hw : 0≤w) : 9*actualN (1+u) (4*u+9+w) 15^2≤4*actualD1 (1+u) (4*u+9+w) 15*actualD2 (1+u) (4*u+9+w) 15 := by
  change 9*N (4*u+9+w) (4*u+9+w) (4*u+9+w) (4*u+9+w) (4*u+9+w) (1+u)^2≤4*D1 (4*u+9+w) (4*u+9+w) (1+u)*D2 (4*u+9+w) (4*u+9+w) (4*u+9+w)
  apply sub_nonneg.mp
  unfold N D1 D2
  ring_nf
  positivity

private theorem pattern16 (u w : ℝ) (hu : 0<u) (hw : 0≤w) : 9*actualN (1+u) (4*u+9+w) 16^2≤4*actualD1 (1+u) (4*u+9+w) 16*actualD2 (1+u) (4*u+9+w) 16 := by
  change 9*N (4*u+9+w) (1+u) (1+u) (1+u) (1+u) (4*u+9+w)^2≤4*D1 (4*u+9+w) (1+u) (4*u+9+w)*D2 (4*u+9+w) (1+u) (1+u)
  apply sub_nonneg.mp
  unfold N D1 D2
  ring_nf
  positivity

private theorem pattern17 (u w : ℝ) (hu : 0<u) (hw : 0≤w) : 9*actualN (1+u) (4*u+9+w) 17^2≤4*actualD1 (1+u) (4*u+9+w) 17*actualD2 (1+u) (4*u+9+w) 17 := by
  change 9*N (4*u+9+w) (4*u+9+w) (1+u) (1+u) (1+u) (4*u+9+w)^2≤4*D1 (4*u+9+w) (4*u+9+w) (4*u+9+w)*D2 (4*u+9+w) (1+u) (1+u)
  apply sub_nonneg.mp
  unfold N D1 D2
  ring_nf
  positivity

private theorem pattern18 (u w : ℝ) (hu : 0<u) (hw : 0≤w) : 0≤actualN (1+u) (4*u+9+w) 18 ∧ actualD1 (1+u) (4*u+9+w) 18*actualD2 (1+u) (4*u+9+w) 18≤actualN (1+u) (4*u+9+w) 18^2 := by
  change 0≤N (4*u+9+w) (1+u) (4*u+9+w) (1+u) (1+u) (4*u+9+w) ∧ D1 (4*u+9+w) (1+u) (4*u+9+w)*D2 (4*u+9+w) (4*u+9+w) (1+u)≤N (4*u+9+w) (1+u) (4*u+9+w) (1+u) (1+u) (4*u+9+w)^2
  constructor
  · unfold N
    ring_nf
    positivity
  · apply sub_nonneg.mp
    unfold N D1 D2
    ring_nf
    positivity

private theorem pattern19 (u w : ℝ) (hu : 0<u) (hw : 0≤w) : 0≤actualN (1+u) (4*u+9+w) 19 ∧ actualD1 (1+u) (4*u+9+w) 19*actualD2 (1+u) (4*u+9+w) 19≤actualN (1+u) (4*u+9+w) 19^2 := by
  change 0≤N (4*u+9+w) (4*u+9+w) (4*u+9+w) (1+u) (1+u) (4*u+9+w) ∧ D1 (4*u+9+w) (4*u+9+w) (4*u+9+w)*D2 (4*u+9+w) (4*u+9+w) (1+u)≤N (4*u+9+w) (4*u+9+w) (4*u+9+w) (1+u) (1+u) (4*u+9+w)^2
  constructor
  · unfold N
    ring_nf
    positivity
  · apply sub_nonneg.mp
    unfold N D1 D2
    ring_nf
    positivity

private theorem pattern20 (u w : ℝ) (hu : 0<u) (hw : 0≤w) : actualN (1+u) (4*u+9+w) 20≤0 := by
  change N (4*u+9+w) (1+u) (1+u) (4*u+9+w) (1+u) (4*u+9+w)≤0
  apply neg_nonneg.mp
  unfold N
  ring_nf
  positivity

private theorem pattern21 (u w : ℝ) (hu : 0<u) (hw : 0≤w) : actualN (1+u) (4*u+9+w) 21≤0 := by
  change N (4*u+9+w) (4*u+9+w) (1+u) (4*u+9+w) (1+u) (4*u+9+w)≤0
  apply neg_nonneg.mp
  unfold N
  ring_nf
  positivity

private theorem pattern22 (u w : ℝ) (hu : 0<u) (hw : 0≤w) : 9*actualN (1+u) (4*u+9+w) 22^2≤4*actualD1 (1+u) (4*u+9+w) 22*actualD2 (1+u) (4*u+9+w) 22 := by
  change 9*N (4*u+9+w) (1+u) (4*u+9+w) (4*u+9+w) (1+u) (4*u+9+w)^2≤4*D1 (4*u+9+w) (1+u) (4*u+9+w)*D2 (4*u+9+w) (4*u+9+w) (1+u)
  apply sub_nonneg.mp
  unfold N D1 D2
  ring_nf
  positivity

private theorem pattern23 (u w : ℝ) (hu : 0<u) (hw : 0≤w) : 9*actualN (1+u) (4*u+9+w) 23^2≤4*actualD1 (1+u) (4*u+9+w) 23*actualD2 (1+u) (4*u+9+w) 23 := by
  change 9*N (4*u+9+w) (4*u+9+w) (4*u+9+w) (4*u+9+w) (1+u) (4*u+9+w)^2≤4*D1 (4*u+9+w) (4*u+9+w) (4*u+9+w)*D2 (4*u+9+w) (4*u+9+w) (1+u)
  apply sub_nonneg.mp
  unfold N D1 D2
  ring_nf
  positivity

private theorem pattern24 (u w : ℝ) (hu : 0<u) (hw : 0≤w) : 9*actualN (1+u) (4*u+9+w) 24^2≤4*actualD1 (1+u) (4*u+9+w) 24*actualD2 (1+u) (4*u+9+w) 24 := by
  change 9*N (4*u+9+w) (1+u) (1+u) (1+u) (4*u+9+w) (4*u+9+w)^2≤4*D1 (4*u+9+w) (1+u) (4*u+9+w)*D2 (4*u+9+w) (1+u) (4*u+9+w)
  apply sub_nonneg.mp
  unfold N D1 D2
  ring_nf
  positivity

private theorem pattern25 (u w : ℝ) (hu : 0<u) (hw : 0≤w) : 0≤actualN (1+u) (4*u+9+w) 25 ∧ actualD1 (1+u) (4*u+9+w) 25*actualD2 (1+u) (4*u+9+w) 25≤actualN (1+u) (4*u+9+w) 25^2 := by
  change 0≤N (4*u+9+w) (4*u+9+w) (1+u) (1+u) (4*u+9+w) (4*u+9+w) ∧ D1 (4*u+9+w) (4*u+9+w) (4*u+9+w)*D2 (4*u+9+w) (1+u) (4*u+9+w)≤N (4*u+9+w) (4*u+9+w) (1+u) (1+u) (4*u+9+w) (4*u+9+w)^2
  constructor
  · unfold N
    ring_nf
    positivity
  · apply sub_nonneg.mp
    unfold N D1 D2
    ring_nf
    positivity

private theorem pattern26 (u w : ℝ) (hu : 0<u) (hw : 0≤w) : 0≤actualN (1+u) (4*u+9+w) 26 ∧ actualD1 (1+u) (4*u+9+w) 26*actualD2 (1+u) (4*u+9+w) 26≤actualN (1+u) (4*u+9+w) 26^2 := by
  change 0≤N (4*u+9+w) (1+u) (4*u+9+w) (1+u) (4*u+9+w) (4*u+9+w) ∧ D1 (4*u+9+w) (1+u) (4*u+9+w)*D2 (4*u+9+w) (4*u+9+w) (4*u+9+w)≤N (4*u+9+w) (1+u) (4*u+9+w) (1+u) (4*u+9+w) (4*u+9+w)^2
  constructor
  · unfold N
    ring_nf
    positivity
  · apply sub_nonneg.mp
    unfold N D1 D2
    ring_nf
    positivity

private theorem pattern28 (u w : ℝ) (hu : 0<u) (hw : 0≤w) : actualN (1+u) (4*u+9+w) 28≤0 := by
  change N (4*u+9+w) (1+u) (1+u) (4*u+9+w) (4*u+9+w) (4*u+9+w)≤0
  apply neg_nonneg.mp
  unfold N
  ring_nf
  positivity

private theorem pattern29 (u w : ℝ) (hu : 0<u) (hw : 0≤w) : 9*actualN (1+u) (4*u+9+w) 29^2≤4*actualD1 (1+u) (4*u+9+w) 29*actualD2 (1+u) (4*u+9+w) 29 := by
  change 9*N (4*u+9+w) (4*u+9+w) (1+u) (4*u+9+w) (4*u+9+w) (4*u+9+w)^2≤4*D1 (4*u+9+w) (4*u+9+w) (4*u+9+w)*D2 (4*u+9+w) (1+u) (4*u+9+w)
  apply sub_nonneg.mp
  unfold N D1 D2
  ring_nf
  positivity

private theorem pattern30 (u w : ℝ) (hu : 0<u) (hw : 0≤w) : 9*actualN (1+u) (4*u+9+w) 30^2≤4*actualD1 (1+u) (4*u+9+w) 30*actualD2 (1+u) (4*u+9+w) 30 := by
  change 9*N (4*u+9+w) (1+u) (4*u+9+w) (4*u+9+w) (4*u+9+w) (4*u+9+w)^2≤4*D1 (4*u+9+w) (1+u) (4*u+9+w)*D2 (4*u+9+w) (4*u+9+w) (4*u+9+w)
  apply sub_nonneg.mp
  unfold N D1 D2
  ring_nf
  positivity

private theorem pattern31 (u w : ℝ) (hu : 0<u) (hw : 0≤w) : 9*actualN (1+u) (4*u+9+w) 31^2≤4*actualD1 (1+u) (4*u+9+w) 31*actualD2 (1+u) (4*u+9+w) 31 := by
  change 9*N (4*u+9+w) (4*u+9+w) (4*u+9+w) (4*u+9+w) (4*u+9+w) (4*u+9+w)^2≤4*D1 (4*u+9+w) (4*u+9+w) (4*u+9+w)*D2 (4*u+9+w) (4*u+9+w) (4*u+9+w)
  apply sub_nonneg.mp
  unfold N D1 D2
  ring_nf
  positivity

private theorem tri10 (u w : ℝ) (hu : 0<u) (hw : 0≤w) : 4*actualN (1+u) (4*u+9+w) 10^2<actualD1 (1+u) (4*u+9+w) 10*actualD2 (1+u) (4*u+9+w) 10 := by
  change 4*N (4*u+9+w) (1+u) (4*u+9+w) (1+u) (4*u+9+w) (1+u)^2<D1 (4*u+9+w) (1+u) (1+u)*D2 (4*u+9+w) (4*u+9+w) (4*u+9+w)
  apply sub_pos.mp
  unfold N D1 D2
  ring_nf
  positivity

private theorem tri17 (u w : ℝ) (hu : 0<u) (hw : 0≤w) : 4*actualN (1+u) (4*u+9+w) 17^2<actualD1 (1+u) (4*u+9+w) 17*actualD2 (1+u) (4*u+9+w) 17 := by
  change 4*N (4*u+9+w) (4*u+9+w) (1+u) (1+u) (1+u) (4*u+9+w)^2<D1 (4*u+9+w) (4*u+9+w) (4*u+9+w)*D2 (4*u+9+w) (1+u) (1+u)
  apply sub_pos.mp
  unfold N D1 D2
  ring_nf
  positivity

private theorem opposite4 (u w : ℝ) (hu : 0<u) (hw : 0≤w) : actualN (1+u) (4*u+9+w) 4<0 ∧ actualD1 (1+u) (4*u+9+w) 4*actualD2 (1+u) (4*u+9+w) 4<actualN (1+u) (4*u+9+w) 4^2 := by
  change N (4*u+9+w) (1+u) (1+u) (4*u+9+w) (1+u) (1+u)<0 ∧ D1 (4*u+9+w) (1+u) (1+u)*D2 (4*u+9+w) (1+u) (1+u)<N (4*u+9+w) (1+u) (1+u) (4*u+9+w) (1+u) (1+u)^2
  constructor
  · apply neg_pos.mp
    unfold N
    ring_nf
    positivity
  · apply sub_pos.mp
    unfold N D1 D2
    ring_nf
    positivity

private theorem opposite5 (u w : ℝ) (hu : 0<u) (hw : 0≤w) : actualN (1+u) (4*u+9+w) 5<0 ∧ actualD1 (1+u) (4*u+9+w) 5*actualD2 (1+u) (4*u+9+w) 5<actualN (1+u) (4*u+9+w) 5^2 := by
  change N (4*u+9+w) (4*u+9+w) (1+u) (4*u+9+w) (1+u) (1+u)<0 ∧ D1 (4*u+9+w) (4*u+9+w) (1+u)*D2 (4*u+9+w) (1+u) (1+u)<N (4*u+9+w) (4*u+9+w) (1+u) (4*u+9+w) (1+u) (1+u)^2
  constructor
  · apply neg_pos.mp
    unfold N
    ring_nf
    positivity
  · apply sub_pos.mp
    unfold N D1 D2
    ring_nf
    positivity

private theorem opposite6 (u w : ℝ) (hu : 0<u) (hw : 0≤w) : actualN (1+u) (4*u+9+w) 6<0 ∧ actualD1 (1+u) (4*u+9+w) 6*actualD2 (1+u) (4*u+9+w) 6<actualN (1+u) (4*u+9+w) 6^2 := by
  change N (4*u+9+w) (1+u) (4*u+9+w) (4*u+9+w) (1+u) (1+u)<0 ∧ D1 (4*u+9+w) (1+u) (1+u)*D2 (4*u+9+w) (4*u+9+w) (1+u)<N (4*u+9+w) (1+u) (4*u+9+w) (4*u+9+w) (1+u) (1+u)^2
  constructor
  · apply neg_pos.mp
    unfold N
    ring_nf
    positivity
  · apply sub_pos.mp
    unfold N D1 D2
    ring_nf
    positivity

private theorem opposite12 (u w : ℝ) (hu : 0<u) (hw : 0≤w) : actualN (1+u) (4*u+9+w) 12<0 ∧ actualD1 (1+u) (4*u+9+w) 12*actualD2 (1+u) (4*u+9+w) 12<actualN (1+u) (4*u+9+w) 12^2 := by
  change N (4*u+9+w) (1+u) (1+u) (4*u+9+w) (4*u+9+w) (1+u)<0 ∧ D1 (4*u+9+w) (1+u) (1+u)*D2 (4*u+9+w) (1+u) (4*u+9+w)<N (4*u+9+w) (1+u) (1+u) (4*u+9+w) (4*u+9+w) (1+u)^2
  constructor
  · apply neg_pos.mp
    unfold N
    ring_nf
    positivity
  · apply sub_pos.mp
    unfold N D1 D2
    ring_nf
    positivity

private theorem opposite20 (u w : ℝ) (hu : 0<u) (hw : 0≤w) : actualN (1+u) (4*u+9+w) 20<0 ∧ actualD1 (1+u) (4*u+9+w) 20*actualD2 (1+u) (4*u+9+w) 20<actualN (1+u) (4*u+9+w) 20^2 := by
  change N (4*u+9+w) (1+u) (1+u) (4*u+9+w) (1+u) (4*u+9+w)<0 ∧ D1 (4*u+9+w) (1+u) (4*u+9+w)*D2 (4*u+9+w) (1+u) (1+u)<N (4*u+9+w) (1+u) (1+u) (4*u+9+w) (1+u) (4*u+9+w)^2
  constructor
  · apply neg_pos.mp
    unfold N
    ring_nf
    positivity
  · apply sub_pos.mp
    unfold N D1 D2
    ring_nf
    positivity

/-- Exact exhaustive polynomial signs on y≥4x+5, a region larger than
the singleton-flat threshold. -/
theorem high_pattern_certificate (x y : ℝ) (hx : 1<x) (hy : 4*x+5≤y) (z : Fin 32) :
    actualN x y z≤0 ∨
      9*actualN x y z^2≤4*actualD1 x y z*actualD2 x y z ∨
      (0≤actualN x y z ∧ actualD1 x y z*actualD2 x y z≤actualN x y z^2) ∨ z=27 := by
  let u:=x-1
  let w:=y-(4*x+5)
  have hu : 0<u := by dsimp [u]; linarith
  have hw : 0≤w := sub_nonneg.mpr hy
  have hx' : 1+u=x := by simp [u]
  have hy' : 4*u+9+w=y := by dsimp [u,w]; ring
  rw [←hx',←hy']
  fin_cases z
  · exact Or.inl (pattern0 u w hu hw)
  · exact Or.inr (Or.inl (pattern1 u w hu hw))
  · exact Or.inr (Or.inl (pattern2 u w hu hw))
  · exact Or.inr (Or.inl (pattern3 u w hu hw))
  · exact Or.inl (pattern4 u w hu hw)
  · exact Or.inl (pattern5 u w hu hw)
  · exact Or.inl (pattern6 u w hu hw)
  · exact Or.inl (pattern7 u w hu hw)
  · exact Or.inr (Or.inl (pattern8 u w hu hw))
  · exact Or.inr (Or.inr (Or.inl (pattern9 u w hu hw)))
  · exact Or.inr (Or.inl (pattern10 u w hu hw))
  · exact Or.inr (Or.inr (Or.inl (pattern11 u w hu hw)))
  · exact Or.inl (pattern12 u w hu hw)
  · exact Or.inr (Or.inl (pattern13 u w hu hw))
  · exact Or.inl (pattern14 u w hu hw)
  · exact Or.inr (Or.inl (pattern15 u w hu hw))
  · exact Or.inr (Or.inl (pattern16 u w hu hw))
  · exact Or.inr (Or.inl (pattern17 u w hu hw))
  · exact Or.inr (Or.inr (Or.inl (pattern18 u w hu hw)))
  · exact Or.inr (Or.inr (Or.inl (pattern19 u w hu hw)))
  · exact Or.inl (pattern20 u w hu hw)
  · exact Or.inl (pattern21 u w hu hw)
  · exact Or.inr (Or.inl (pattern22 u w hu hw))
  · exact Or.inr (Or.inl (pattern23 u w hu hw))
  · exact Or.inr (Or.inl (pattern24 u w hu hw))
  · exact Or.inr (Or.inr (Or.inl (pattern25 u w hu hw)))
  · exact Or.inr (Or.inr (Or.inl (pattern26 u w hu hw)))
  · exact Or.inr (Or.inr (Or.inr rfl))
  · exact Or.inl (pattern28 u w hu hw)
  · exact Or.inr (Or.inl (pattern29 u w hu hw))
  · exact Or.inr (Or.inl (pattern30 u w hu hw))
  · exact Or.inr (Or.inl (pattern31 u w hu hw))

private theorem triangle_actual_certificate (x y : ℝ) (hx : 1<x) (hy : 4*x+5≤y)
    (z : Fin 32) (hz : z=10 ∨ z=17) :
    4*actualN x y z^2<actualD1 x y z*actualD2 x y z := by
  let u:=x-1
  let w:=y-(4*x+5)
  have hu : 0<u := by dsimp [u]; linarith
  have hw : 0≤w := sub_nonneg.mpr hy
  have hx' : 1+u=x := by simp [u]
  have hy' : 4*u+9+w=y := by dsimp [u,w]; ring
  rw [←hx',←hy']
  rcases hz with hz|hz
  · subst z; exact tri10 u w hu hw
  · subst z; exact tri17 u w hu hw

/-- A high opposite pair with at most one other high transverse occurrence
is strictly nonordinary in the certified high resource region. -/
theorem high_opposite_nonordinary (x y : ℝ) (hx : 1<x) (hy : 4*x+5≤y)
    (z : Fin 32) (hz : z=4 ∨ z=5 ∨ z=6 ∨ z=12 ∨ z=20) :
    actualN x y z<0 ∧ actualD1 x y z*actualD2 x y z<actualN x y z^2 := by
  let u:=x-1
  let w:=y-(4*x+5)
  have hu : 0<u := by dsimp [u]; linarith
  have hw : 0≤w := sub_nonneg.mpr hy
  have hx' : 1+u=x := by simp [u]
  have hy' : 4*u+9+w=y := by dsimp [u,w]; ring
  rw [←hx',←hy']
  rcases hz with hz|hz|hz|hz|hz
  · subst z; exact opposite4 u w hu hw
  · subst z; exact opposite5 u w hu hw
  · subst z; exact opposite6 u w hu hw
  · subst z; exact opposite12 u w hu hw
  · subst z; exact opposite20 u w hu hw

private theorem high_pick_pos (x y : ℝ) (z : Fin 32) (k : ℕ) (hx : 1<x) (hy : 1<y) :
    1<pick z k x y := by unfold pick; split <;> assumption

/-- Every ordinary high occurrence except the uniquely placed opposite-low
five-high chart has actual raw cosine at most 2/3. -/
theorem ordinary_high_raw_le (x y : ℝ) (z : Fin 32)
    (hx : 1<x) (hy : 1<y) (ht : 4*x+5≤y)
    (hord : (gram y (pick z 0 x y) (pick z 1 x y) (pick z 2 x y)
      (pick z 3 x y) (pick z 4 x y)).det<0)
    (hz : z≠27) : actualRaw x y z≤2/3 := by
  obtain ⟨⟨h1,h2⟩,_,hdet⟩ := original_cosine_interface y (pick z 0 x y) (pick z 1 x y)
    (pick z 2 x y) (pick z 3 x y) (pick z 4 x y) hy
    (high_pick_pos x y z 0 hx hy) (high_pick_pos x y z 1 hx hy)
    (high_pick_pos x y z 2 hx hy) (high_pick_pos x y z 3 hx hy)
    (high_pick_pos x y z 4 hx hy)
  change 0<actualD1 x y z at h1
  change 0<actualD2 x y z at h2
  have hs : 0<Real.sqrt (actualD1 x y z*actualD2 x y z) := Real.sqrt_pos.2 (mul_pos h1 h2)
  have hsq := Real.sq_sqrt (mul_pos h1 h2).le
  have hOrd : actualN x y z^2<actualD1 x y z*actualD2 x y z := sub_pos.mp (hdet.mp hord)
  change actualN x y z/Real.sqrt (actualD1 x y z*actualD2 x y z)≤2/3
  rcases high_pattern_certificate x y hx ht z with h|h|h|h
  · exact (div_nonpos_of_nonpos_of_nonneg h hs.le).trans (by norm_num)
  · apply (div_le_iff₀ hs).2
    by_contra! hh
    have hmul := mul_pos (show 0<actualN x y z-(2/3)*Real.sqrt (actualD1 x y z*actualD2 x y z) by linarith)
      (show 0<actualN x y z+(2/3)*Real.sqrt (actualD1 x y z*actualD2 x y z) by linarith)
    nlinarith
  · exact False.elim ((not_lt_of_ge h.2) hOrd)
  · exact False.elim (hz h)

/-- The high target on a three-high triangular face has actual raw cosine
strictly less than 1/2 throughout the singleton threshold region. -/
theorem high_triangle_raw_lt (x y : ℝ) (z : Fin 32) (hx : 1<x) (hy : 1<y)
    (ht : 4*x+5≤y) (hz : z=10 ∨ z=17) :
    actualRaw x y z<1/2 := by
  have hh := triangle_actual_certificate x y hx ht z hz
  obtain ⟨⟨hD1,hD2⟩,_,_⟩ := original_cosine_interface y (pick z 0 x y) (pick z 1 x y)
    (pick z 2 x y) (pick z 3 x y) (pick z 4 x y) hy
    (high_pick_pos x y z 0 hx hy) (high_pick_pos x y z 1 hx hy)
    (high_pick_pos x y z 2 hx hy) (high_pick_pos x y z 3 hx hy)
    (high_pick_pos x y z 4 hx hy)
  change 0<actualD1 x y z at hD1
  change 0<actualD2 x y z at hD2
  have hs : 0<Real.sqrt (actualD1 x y z*actualD2 x y z) := Real.sqrt_pos.2 (mul_pos hD1 hD2)
  have hsq := Real.sq_sqrt (mul_pos hD1 hD2).le
  change actualN x y z/Real.sqrt (actualD1 x y z*actualD2 x y z)<1/2
  apply (div_lt_iff₀ hs).2
  by_contra! hbad
  have hmul := mul_nonneg (show 0≤actualN x y z-(1/2)*Real.sqrt (actualD1 x y z*actualD2 x y z) by linarith)
    (show 0≤actualN x y z+(1/2)*Real.sqrt (actualD1 x y z*actualD2 x y z) by linarith)
  nlinarith

end D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPBichromaticHighResource
