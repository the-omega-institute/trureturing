/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/SignPatterns/ReductionSort
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: none
   digest: Reduction sort for compatible planar triangulations. -/


namespace CompatibleTriangulations

namespace PackedSignSearch

def insertSorted {α : Type} (le : α → α → Bool) (item : α) : List α → List α
  | [] => [item]
  | head :: tail =>
    if le item head then item :: head :: tail
    else head :: insertSorted le item tail

def sortForKernel {α : Type} (le : α → α → Bool) : List α → List α
  | [] => []
  | head :: tail => insertSorted le head (sortForKernel le tail)

end PackedSignSearch

end CompatibleTriangulations
