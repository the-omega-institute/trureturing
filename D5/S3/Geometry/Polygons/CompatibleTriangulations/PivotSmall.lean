/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/PivotSmall
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/Polygons/CompatibleTriangulations/ThroughEight.compatible_through_eight; premises=D5/S3/Geometry/Polygons/CompatibleTriangulations/PivotSmall.pivot3,D5/S3/Geometry/Polygons/CompatibleTriangulations/PivotSmall.pivot4,D5/S3/Geometry/Polygons/CompatibleTriangulations/PivotSmall.pivot5,D5/S3/Geometry/Polygons/CompatibleTriangulations/PivotSmall.pivot6
   digest: Pivot small for compatible planar triangulations. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.SignPatterns.PivotOrbit
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.RowData3
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.RowData4
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.RowData5
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.RowData6

namespace CompatibleTriangulations

open PackedSignSearch
theorem pivot3 : checkPivotCoverage 2 rows3 = true := by decide +kernel
theorem pivot4 : checkPivotCoverage 3 rows4 = true := by decide +kernel
theorem pivot5 : checkPivotCoverage 4 rows5 = true := by decide +kernel
theorem pivot6 : checkPivotCoverage 5 rows6 = true := by decide +kernel
theorem pairs3 : checkPairs rows3 = true := by decide +kernel
theorem pairs4 : checkPairs rows4 = true := by decide +kernel
theorem pairs5 : checkPairs rows5 = true := by decide +kernel
theorem pairs6 : checkPairs rows6 = true := by decide +kernel

theorem compatible_sorted_through_six (n : Nat) (p q : Fin n → CTPoint)
    (lo : 3 ≤ n) (hi : n ≤ 6)
    (hp : ctGeneral p) (hq : ctGeneral q)
    (hxp : StrictMono (fun i => (p i).1)) (hxq : StrictMono (fun i => (q i).1))
    (hh : (ctBoundary p).ncard = (ctBoundary q).ncard) :
    ∃ e : Fin n ≃ Fin n, ctCompatible p (q ∘ e) := by
  have sizes : n=3 ∨ n=4 ∨ n=5 ∨ n=6 := by omega
  rcases sizes with rfl | rfl | rfl | rfl
  · exact sortedCompatible_of_pivotCensus (by decide) (by decide) rows3 rows3_check pivot3 pairs3 hp hq hxp hxq hh
  · exact sortedCompatible_of_pivotCensus (by decide) (by decide) rows4 rows4_check pivot4 pairs4 hp hq hxp hxq hh
  · exact sortedCompatible_of_pivotCensus (by decide) (by decide) rows5 rows5_check pivot5 pairs5 hp hq hxp hxq hh
  · exact sortedCompatible_of_pivotCensus (by decide) (by decide) rows6 rows6_check pivot6 pairs6 hp hq hxp hxq hh

end CompatibleTriangulations
