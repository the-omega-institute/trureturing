/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/NineVertices/Target52/TreeData/Branches3840
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/NineVertices/Target52/Upper.roots_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/NineVertices/Target52/Upper.roots_checked
   digest: Store the catalog-indexed adaptive prefix trees. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target52.TreeData.Branches3840.Roots3840
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target52.TreeData.Branches3840.Roots4026

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target52

def rootFrom3840 (i : Nat) : Tree 3 :=
  if i < 4026 then rootsFrom3840 i else rootsFrom4026 i

set_option linter.style.longLine.maxLineLength 117

end D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target52
