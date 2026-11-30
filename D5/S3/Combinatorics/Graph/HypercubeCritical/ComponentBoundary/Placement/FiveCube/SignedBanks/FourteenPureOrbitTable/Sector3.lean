/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/FourteenPureOrbitTable/Sector3
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Orbit witness data and exact exterior modular row inputs. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.FourteenPureOrbitTable.Types

/-! Orbit witnesses and modular obstructions for sector 3. -/

set_option autoImplicit false
set_option maxRecDepth 10000

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourteenPureOrbitData

open Q9MonochromaticProfiles (Mask)

def references3 : Array Reference := #[
  .modular 1638 [⟨false, 1, [(0, 2), (3, 2)]⟩],
  .modular 2454 [⟨false, 1, [(0, 1), (3, 1), (5, 2), (9, 1)]⟩],
  .modular 2992 [⟨false, 4, [(0, 2), (12, 2)]⟩, ⟨true, 1, [(0, 2), (3, 2)]⟩],
  .modular 5734 [⟨false, 1, [(0, 2), (3, 2)]⟩, ⟨true, 4, [(0, 1), (5, 1), (6, 2), (12, 1)]⟩],
  .modular 28950 [⟨false, 1, [(0, 1), (3, 1), (5, 2), (9, 1)]⟩],
  .modular 10646 [⟨false, 1, [(0, 1), (3, 1), (5, 2), (9, 1)]⟩, ⟨true, 5, [(1, 2), (4, 1), (7, 1), (13, 2)]⟩],
  .modular 53798 [⟨false, 1, [(0, 2), (3, 2)]⟩, ⟨true, 4, [(3, 1), (5, 1), (15, 1)]⟩],
  .modular 49968 [⟨true, 1, [(0, 1), (3, 1), (5, 2), (9, 1)]⟩],
  .modular 24854 [⟨false, 1, [(0, 1), (3, 1), (5, 2), (9, 1)]⟩, ⟨true, 12, [(1, 1), (2, 2), (4, 2), (13, 1), (14, 2)]⟩],
  .modular 26208 [⟨false, 5, [(4, 2), (7, 2)]⟩, ⟨true, 1, [(0, 1), (3, 1), (5, 2), (9, 1)]⟩],
  .modular 27024 [⟨false, 4, [(0, 1), (5, 1), (6, 2), (12, 1)]⟩, ⟨true, 1, [(0, 2), (3, 2)]⟩],
  .modular 38496 [⟨false, 5, [(1, 2), (4, 1), (7, 1), (13, 2)]⟩, ⟨true, 1, [(0, 1), (3, 1), (5, 2), (9, 1)]⟩],
  .modular 39312 [⟨false, 4, [(5, 2), (6, 1)]⟩, ⟨true, 1, [(0, 2), (3, 2)]⟩]]

def blocks3 : Array (List Witness) := #[
  [],
  [],
  [],
  [],
  [],
  [],
  [
  ⟨1638, 0, 7, 3, false⟩
  ],
  [],
  [],
  [
  ⟨2454, 1, 7, 3, false⟩
  ],
  [],
  [
  ⟨2992, 2, 7, 3, false⟩
  ],
  [],
  [
  ⟨3536, 2, 7, 0, false⟩
  ],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [
  ⟨5734, 3, 7, 0, false⟩
  ],
  [
  ⟨6000, 4, 7, 3, true⟩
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
  ⟨10646, 5, 7, 3, false⟩
  ],
  [],
  [],
  [],
  [
  ⟨11728, 6, 7, 3, true⟩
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
  [
  ⟨15552, 7, 1, 3, false⟩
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
  ⟨18838, 5, 7, 0, false⟩
  ],
  [],
  [
  ⟨19376, 6, 7, 0, true⟩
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
  [
  ⟨23200, 7, 7, 3, false⟩
  ],
  [],
  [],
  [],
  [],
  [],
  [],
  [
  ⟨24854, 8, 7, 0, false⟩
  ],
  [],
  [],
  [],
  [],
  [
  ⟨26208, 9, 7, 3, false⟩
  ],
  [],
  [
  ⟨26758, 8, 7, 3, false⟩
  ],
  [
  ⟨27024, 10, 7, 3, false⟩
  ],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [
  ⟨28950, 4, 7, 0, false⟩
  ],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [
  ⟨31120, 3, 7, 3, true⟩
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
  ⟨34406, 3, 7, 3, false⟩
  ],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [
  ⟨36576, 4, 7, 0, true⟩
  ],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [
  ⟨38496, 11, 7, 3, false⟩
  ],
  [],
  [],
  [
  ⟨39312, 12, 7, 3, false⟩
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
  ⟨42320, 7, 7, 0, false⟩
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
  [
  ⟨46150, 6, 7, 0, false⟩
  ],
  [],
  [
  ⟨46688, 5, 7, 0, true⟩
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
  ⟨49968, 7, 1, 0, false⟩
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
  [
  ⟨53798, 6, 7, 3, false⟩
  ],
  [],
  [],
  [],
  [
  ⟨54880, 5, 7, 3, true⟩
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
  ⟨59526, 4, 7, 3, false⟩
  ],
  [
  ⟨59792, 3, 7, 0, true⟩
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
]

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourteenPureOrbitData
