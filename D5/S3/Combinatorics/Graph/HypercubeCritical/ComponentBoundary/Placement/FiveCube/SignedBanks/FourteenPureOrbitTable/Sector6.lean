/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/FourteenPureOrbitTable/Sector6
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Orbit witness data and exact exterior modular row inputs. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.FourteenPureOrbitTable.Types

/-! Orbit witnesses and modular obstructions for sector 6. -/

set_option autoImplicit false
set_option maxRecDepth 10000

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourteenPureOrbitData

open Q9MonochromaticProfiles (Mask)

def references6 : Array Reference := #[
  .modular 5910 [⟨false, 8, [(0, 2), (3, 2), (5, 1)]⟩, ⟨true, 15, [(1, 1), (2, 1), (7, 1)]⟩],
  .named 25,
  .modular 10518 [⟨false, 1, [(0, 1), (3, 1), (5, 2), (9, 1)]⟩, ⟨true, 3, [(1, 1), (2, 1), (7, 1), (11, 2)]⟩],
  .modular 11030 [⟨false, 2, [(0, 2), (3, 1), (6, 2), (10, 1)]⟩, ⟨true, 3, [(1, 1), (2, 1), (7, 1), (11, 2)]⟩],
  .modular 26118 [⟨false, 1, [(0, 2), (3, 2)]⟩, ⟨true, 3, [(7, 1), (13, 1), (14, 1)]⟩],
  .modular 26902 [⟨false, 1, [(0, 1), (3, 1), (5, 2), (9, 1)]⟩, ⟨true, 3, [(1, 1), (2, 1), (7, 1), (11, 2)]⟩],
  .named 24]

def blocks6 : Array (List Witness) := #[
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [
  ⟨5910, 0, 14, 7, true⟩, ⟨5930, 1, 2, 7, false⟩, ⟨5964, 1, 8, 7, false⟩, ⟨6000, 1, 14, 7, false⟩
  ],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [
  ⟨10518, 2, 2, 0, false⟩
  ],
  [],
  [
  ⟨11030, 3, 2, 7, true⟩
  ],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [
  ⟨15380, 4, 14, 0, false⟩, ⟨15400, 4, 14, 7, false⟩
  ],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [
  ⟨18710, 2, 8, 0, false⟩
  ],
  [],
  [],
  [],
  [
  ⟨19734, 3, 8, 7, true⟩
  ],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [
  ⟨23058, 4, 12, 0, false⟩, ⟨23112, 4, 12, 7, false⟩
  ],
  [],
  [],
  [],
  [],
  [],
  [],
  [
  ⟨24854, 2, 14, 0, false⟩
  ],
  [],
  [],
  [],
  [],
  [
  ⟨26118, 4, 6, 0, false⟩, ⟨26208, 4, 6, 7, false⟩
  ],
  [],
  [],
  [
  ⟨26902, 5, 14, 7, true⟩
  ],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [
  ⟨28950, 3, 14, 7, true⟩
  ],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [
  ⟨34408, 2, 14, 7, false⟩
  ],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [
  ⟨36456, 3, 14, 7, false⟩
  ],
  [],
  [],
  [],
  [
  ⟨37480, 2, 8, 7, false⟩
  ],
  [],
  [
  ⟨37992, 2, 2, 7, false⟩
  ],
  [],
  [
  ⟨38504, 5, 14, 7, false⟩
  ],
  [],
  [],
  [
  ⟨39202, 6, 14, 0, false⟩, ⟨39236, 6, 14, 7, false⟩
  ],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [
  ⟨42250, 6, 8, 0, false⟩, ⟨42320, 6, 8, 7, false⟩
  ],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [
  ⟨45672, 3, 8, 7, false⟩
  ],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [
  ⟨49932, 6, 2, 0, false⟩, ⟨49968, 6, 2, 7, false⟩
  ],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [
  ⟨54376, 3, 2, 7, false⟩
  ],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [
  ⟨59406, 1, 14, 7, true⟩, ⟨59442, 1, 8, 7, true⟩, ⟨59476, 1, 2, 7, true⟩, ⟨59496, 0, 14, 7, false⟩
  ],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
]

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourteenPureOrbitData
