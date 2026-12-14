/- GID: D5/S3/Geometry/Polygons/Roldan/FourPiece/DefectTwo/CutDecisions
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/Polygons/Roldan/FourPiece/DefectTwo/LowerPell.pell_of_lower_sides; premises=D5/S3/Geometry/Polygons/Roldan/FourPiece/DefectTwo/CutDecisions.capJumps31,D5/S3/Geometry/Polygons/Roldan/FourPiece/DefectTwo/CutDecisions.capJumps43,D5/S3/Geometry/Polygons/Roldan/FourPiece/DefectTwo/CutDecisions.capJumps74,D5/S3/Geometry/Polygons/Roldan/FourPiece/DefectTwo/CutDecisions.capJumps191,D5/S3/Geometry/Polygons/Roldan/FourPiece/DefectTwo/CutDecisions.capJumps265,D5/S3/Geometry/Polygons/Roldan/FourPiece/DefectTwo/CutDecisions.capJumps1177
   digest: Certified area jumps for excluding balanced complement cuts. -/

import D5.S3.Geometry.Polygons.Roldan.FourPiece.DefectTwo.CutCertificates

/-! Certified area jumps for excluding balanced complement cuts. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.Polygons.Roldan.FourPiece.Lower
open D5.S3.Geometry.Polygons.Roldan.Lattice (Bounds)
open D5.S3.Geometry.Polygons.Roldan.Interfaces (Axis)

/-- Two consecutive integer cut levels that jump over the admissible area range. -/
structure AreaJump (n : ℤ) (B : Bounds) (a : Axis) (u : Bool) where
  level : ℤ
  below : 2*fastArea (clip B a (if u then level+1 else level-1) u) - 3*n^2 < -3
  above : 3 < 2*fastArea (clip B a level u) - 3*n^2

theorem AreaJump.excludes {n : ℤ} {B : Bounds} {a : Axis} {u : Bool}
    (jump : AreaJump n B a u) (t : ℤ) : ¬nearAt n B a t u := by
  obtain ⟨s,lo,hi⟩ := jump
  rintro ⟨h₁,h₂⟩
  cases u
  · by_cases h : t ≤ s-1
    · have hM := clip_area_mono B a false h
      simp only [Bool.false_eq_true, ↓reduceIte] at lo
      omega
    · have hM := clip_area_mono B a false (show s ≤ t by omega)
      omega
  · by_cases h : s+1 ≤ t
    · have hM := clip_area_mono B a true h
      simp only [↓reduceIte] at lo
      omega
    · have hM := clip_area_mono B a true (show t ≤ s by omega)
      omega

/-- The two orientations on each nonhorizontal axis of a cap complement. -/
structure CapJumps (n k : ℤ) where
  xLower : AreaJump n (capComplement n k) .x false
  xUpper : AreaJump n (capComplement n k) .x true
  sumLower : AreaJump n (capComplement n k) .sum false
  sumUpper : AreaJump n (capComplement n k) .sum true

def capJumps31 : CapJumps 31 13 where
  xLower := ⟨-3, by decide +kernel, by decide +kernel⟩
  xUpper := ⟨12, by decide +kernel, by decide +kernel⟩
  sumLower := ⟨-12, by decide +kernel, by decide +kernel⟩
  sumUpper := ⟨3, by decide +kernel, by decide +kernel⟩

def capJumps43 : CapJumps 43 18 where
  xLower := ⟨-5, by decide +kernel, by decide +kernel⟩
  xUpper := ⟨17, by decide +kernel, by decide +kernel⟩
  sumLower := ⟨-17, by decide +kernel, by decide +kernel⟩
  sumUpper := ⟨5, by decide +kernel, by decide +kernel⟩

def capJumps74 : CapJumps 74 31 where
  xLower := ⟨-9, by decide +kernel, by decide +kernel⟩
  xUpper := ⟨30, by decide +kernel, by decide +kernel⟩
  sumLower := ⟨-30, by decide +kernel, by decide +kernel⟩
  sumUpper := ⟨9, by decide +kernel, by decide +kernel⟩

def capJumps191 : CapJumps 191 80 where
  xLower := ⟨-23, by decide +kernel, by decide +kernel⟩
  xUpper := ⟨78, by decide +kernel, by decide +kernel⟩
  sumLower := ⟨-78, by decide +kernel, by decide +kernel⟩
  sumUpper := ⟨23, by decide +kernel, by decide +kernel⟩

def capJumps265 : CapJumps 265 111 where
  xLower := ⟨-32, by decide +kernel, by decide +kernel⟩
  xUpper := ⟨108, by decide +kernel, by decide +kernel⟩
  sumLower := ⟨-108, by decide +kernel, by decide +kernel⟩
  sumUpper := ⟨32, by decide +kernel, by decide +kernel⟩

def capJumps1177 : CapJumps 1177 493 where
  xLower := ⟨-146, by decide +kernel, by decide +kernel⟩
  xUpper := ⟨482, by decide +kernel, by decide +kernel⟩
  sumLower := ⟨-482, by decide +kernel, by decide +kernel⟩
  sumUpper := ⟨146, by decide +kernel, by decide +kernel⟩

end D5.S3.Geometry.Polygons.Roldan.FourPiece.Lower
