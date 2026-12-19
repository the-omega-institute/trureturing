/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/Certificates/Meshes/RowData6
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/Polygons/CompatibleTriangulations/ThroughEight.compatible_through_eight; premises=D5/S3/Geometry/Polygons/CompatibleTriangulations/Certificates/Meshes/RowData6.rows6_check
   digest: Row data6 for compatible planar triangulations. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.Geometry.FamilyRows

namespace CompatibleTriangulations

open PackedSignSearch

def rows6 : List FamilyRow := [
  ⟨0, 2910342, [(8261,100001279056725528)]⟩,
  ⟨524288, 354437, [(37960,964323174710128003777)]⟩,
  ⟨786432, 354437, [(37960,964323174710128003777)]⟩,
  ⟨983040, 43140, [(75456,227548475639810690)]⟩,
  ⟨983552, 43140, [(75456,1523073239385354291842)]⟩,
  ⟨131840, 362629, [(37960,642363497583294593)]⟩,
  ⟨851976, 44164, [(75456,982733938373790288578)]⟩,
  ⟨1032960, 5251, [(38504,208581938712431171),(536860,228346817600301635),(566824,1525466620109200566851)]⟩,
  ⟨901256, 5251, [(38504,99998634990905923),(566824,1509328287425484307011)]⟩,
  ⟨917504, 43140, [(75456,227548475639810690)]⟩,
  ⟨918016, 43140, [(75456,1523073239385354291842)]⟩,
  ⟨393984, 43140, [(75456,2114612052037307222658)]⟩,
  ⟨1032192, 5251, [(38504,98028242508462659),(536860,66472328685472323)]⟩,
  ⟨1032704, 5251, [(38504,98028242508462659),(536860,210552321517603395),(566824,1525466620109200566851)]⟩,
  ⟨508672, 5251, [(38504,208581938712431171),(536860,97997593722534467),(566824,1525466620109200566851)]⟩,
  ⟨508800, 5251, [(536860,97997593722534467),(566824,1525466620109200566851)]⟩
]

theorem rows6_check : (rows6.all (FamilyRow.check 5)) = true := by
  decide +kernel

end CompatibleTriangulations
