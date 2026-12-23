/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/Certificates/Meshes/Part3/Family8Block207
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/Polygons/CompatibleTriangulations/ThroughEight.compatible_through_eight; premises=D5/S3/Geometry/Polygons/CompatibleTriangulations/Certificates/Meshes/Part3/Family8Block207.verified
   digest: Replay the eight-point triangulation certificates in group 207. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.Geometry.FamilyRows

namespace CompatibleTriangulations

open PackedSignSearch

def Family8Block207.rows : List FamilyRow := [
  ⟨9005017378652160, 7299, [(36322614585352,1574138070301936908015774232133),(1207272913510416,1458929464618955844453552778174021),(4574153418760,127386577118075137580351045),(1130616337211400,929210297691936356664862862917)]⟩,
  ⟨12382729983230720, 7299, [(36322614585352,471409096816062508063762427461),(1207272913510416,4116637107721213779436569515814469),(36318818611744,114792545673603417440566853),(1126320834643360,262327608943243878508846661),(1130616337211400,551565714360965752951686049349)]⟩,
  ⟨9005017378652168, 7299, [(1207272913510416,5022831501783097680481627184328261),(4574153418760,415747777289646455265746501),(1130616337211400,1226277103434893767497227755077)]⟩
]

theorem Family8Block207.verified : (Family8Block207.rows.all (FamilyRow.check 7)) = true := by
  decide +kernel

end CompatibleTriangulations
