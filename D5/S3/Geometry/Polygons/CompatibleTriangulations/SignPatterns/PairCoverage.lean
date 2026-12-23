/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/SignPatterns/PairCoverage
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: none
   digest: Pair coverage for compatible planar triangulations. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.SignPatterns.PairPatterns

namespace CompatibleTriangulations

namespace PackedSignSearch

theorem checkPairs_of_patterns {rows : List FamilyRow} {candidates : List (Nat × List Nat)}
    (covers : rows.all (fun row => candidates.contains (pattern row)) = true)
    (agrees : candidates.all (fun p => candidates.all (patternPair p)) = true) :
    checkPairs rows = true := by
  have included : ∀ p ∈ patterns rows, p ∈ candidates := by
    intro p hp
    unfold patterns at hp
    obtain ⟨row, hRow, rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hp)
    exact List.contains_iff_mem.mp (List.all_eq_true.mp covers row hRow)
  unfold checkPairs
  refine List.all_eq_true.mpr fun p hp => List.all_eq_true.mpr fun q hq => ?_
  exact List.all_eq_true.mp (List.all_eq_true.mp agrees p (included p hp)) q (included q hq)

end PackedSignSearch

end CompatibleTriangulations
