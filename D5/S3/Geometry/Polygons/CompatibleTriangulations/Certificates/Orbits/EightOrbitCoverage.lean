/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/Certificates/Orbits/EightOrbitCoverage
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/Polygons/CompatibleTriangulations/SignPatterns/GeometryFromTree.geometry_of_tree_orbits; premises=D5/S3/Geometry/Polygons/CompatibleTriangulations/Certificates/Orbits/EightOrbitCoverage.eight_orbits
   digest: Connect all normalized prefixes to checked relabelling certificates. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Orbits.TreeOrbitAll8

namespace CompatibleTriangulations

open PackedSignSearch

theorem eight_orbits :
    ∀ mask ∈ pivotHeads 8 35, ∃ ws,
      checkTreeList orbitTree8 (checkedPivotTail8 mask) ws = true := by
  have coverage : pivotHeads 8 35 = treeOrbitEntries8.map Prod.fst := by
    decide +kernel
  intro mask hm
  have hm' : mask ∈ treeOrbitEntries8.map Prod.fst := coverage ▸ hm
  obtain ⟨⟨headMask,ws⟩,hp,eq⟩ := List.mem_map.mp hm'
  have entry : (mask,ws) ∈ treeOrbitEntries8 := eq ▸ hp
  exact ⟨ws,List.all_eq_true.mp treeOrbitEntries8_accepted (mask,ws) entry⟩

end CompatibleTriangulations
