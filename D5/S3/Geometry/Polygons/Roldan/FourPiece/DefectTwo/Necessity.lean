/- GID: D5/S3/Geometry/Polygons/Roldan/FourPiece/DefectTwo/Necessity
   generality: I
   mirror-B: D5/B/S3/Geometry/Polygons/Roldan/FourPiece/DefectTwo/Necessity
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: none
   digest: The Pell condition for defect-two partitions of a regular lattice hexagon. -/

import D5.S3.Geometry.Polygons.Roldan.FourPiece.DefectTwo.LowerPell
import D5.S3.Geometry.Polygons.Roldan.FourPiece.DefectTwo.SideTwo

/-! The Pell condition for defect-two partitions of a regular lattice hexagon. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.Polygons.Roldan.FourPiece

theorem Partitions.pell_of_defect_two {n : ℤ} {p : Pieces4}
    (hn : 2 ≤ n) (hp : Partitions n p) (hnc : Noncongruent p) (hd : defect p = 2) :
    ∃ m x : ℤ, 0 < m ∧ 0 < x ∧ n = 2*m ∧ x^2-10*m^2 = 1 := by
  by_cases h : n = 2
  · subst n
    exact (hp.no_defect_two_side_two hnc hd).elim
  · exact hp.pell_of_side_ge_three (by omega) hnc hd

end D5.S3.Geometry.Polygons.Roldan.FourPiece
