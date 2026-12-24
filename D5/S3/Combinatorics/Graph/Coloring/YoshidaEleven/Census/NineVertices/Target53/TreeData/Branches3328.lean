/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/NineVertices/Target53/TreeData/Branches3328
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/NineVertices/Target53/Upper.roots_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/NineVertices/Target53/Upper.roots_checked
   digest: Store the catalog-indexed adaptive prefix trees. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target53.TreeData.Branches3328.Roots3328
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target53.TreeData.Branches3328.Roots3507

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target53

def rootFrom3328 (i : Nat) : Tree 3 :=
  if i < 3507 then rootsFrom3328 i else rootsFrom3507 i

set_option linter.style.longLine.maxLineLength 117

end D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target53
