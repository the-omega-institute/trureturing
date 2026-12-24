/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/NineVertices/Target52/TreeData/Branches2048
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/NineVertices/Target52/Upper.roots_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/NineVertices/Target52/Upper.roots_checked
   digest: Store the catalog-indexed adaptive prefix trees. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target52.TreeData.Branches2048.Roots2048
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target52.TreeData.Branches2048.Roots2232

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target52

def rootFrom2048 (i : Nat) : Tree 3 :=
  if i < 2232 then rootsFrom2048 i else rootsFrom2232 i

set_option linter.style.longLine.maxLineLength 117

end D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target52
