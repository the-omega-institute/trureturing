/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/Geometry/SortedReduction
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: none
   digest: Sorted reduction for compatible planar triangulations. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.Geometry.MeshShear

namespace CompatibleTriangulations

open Set

theorem sorted_shear {n : ℕ} {p : Fin n → CTPoint} (hp : ctGeneral p) :
    ∃ (s : ℝ) (e : Equiv.Perm (Fin n)),
      StrictMono (fun i => (ReflexivityWalk.shear s (p (e i))).1) := by
  obtain ⟨s, hs⟩ := ReflexivityWalk.exists_distinct_horizontal p hp.1
  let xs : Fin n → ℝ := fun i => (ReflexivityWalk.shear s (p i)).1
  let e := Tuple.sort xs
  exact ⟨s, e, (Tuple.monotone_sort xs).strictMono_of_injective (hs.comp e.injective)⟩

end CompatibleTriangulations
