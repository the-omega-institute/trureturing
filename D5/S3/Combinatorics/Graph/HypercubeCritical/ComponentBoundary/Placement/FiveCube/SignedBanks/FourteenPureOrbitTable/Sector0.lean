/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/FourteenPureOrbitTable/Sector0
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Orbit witness data and exact exterior modular row inputs. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.FourteenPureOrbitTable.Types

/-! Orbit witnesses and modular obstructions for sector 0. -/

set_option autoImplicit false
set_option maxRecDepth 10000

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourteenPureOrbitData

open Q9MonochromaticProfiles (Mask)

def references0 : Array Reference := #[
  .named 0,
  .modular 10644 [⟨false, 2, [(0, 2), (3, 1), (6, 2), (10, 1)]⟩, ⟨true, 3, [(1, 1), (2, 1), (7, 1), (11, 2)]⟩],
  .named 1,
  .modular 18836 [⟨false, 2, [(0, 2), (3, 1), (6, 2), (10, 1)]⟩, ⟨true, 3, [(1, 1), (2, 1), (7, 1), (11, 2)]⟩],
  .modular 18900 [⟨false, 8, [(0, 1), (3, 2), (5, 1), (10, 2), (12, 1)]⟩, ⟨true, 3, [(1, 1), (2, 1), (7, 1), (11, 2)]⟩],
  .modular 43348 [⟨false, 2, [(0, 2), (5, 2), (12, 2)]⟩, ⟨true, 3, [(1, 1), (4, 2), (13, 1)]⟩],
  .modular 27028 [⟨false, 2, [(0, 2), (3, 1), (6, 2), (10, 1)]⟩, ⟨true, 3, [(1, 1), (2, 1), (7, 1), (11, 2)]⟩]]

def blocks0 : Array (List Witness) := #[
  [],
  [],
  [],
  [
  ⟨828, 0, 5, 1, false⟩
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
  [
  ⟨5736, 1, 5, 1, false⟩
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
  [
  ⟨10644, 1, 5, 0, false⟩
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
  [
  ⟨15552, 2, 5, 1, false⟩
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
  ⟨18836, 3, 1, 0, false⟩, ⟨18900, 4, 5, 1, true⟩
  ],
  [],
  [],
  [],
  [
  ⟨19860, 4, 3, 1, true⟩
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
  ⟨22184, 5, 2, 1, false⟩
  ],
  [],
  [],
  [],
  [
  ⟨23144, 5, 4, 1, false⟩
  ],
  [],
  [],
  [],
  [],
  [],
  [],
  [
  ⟨24980, 3, 3, 0, false⟩, ⟨25044, 4, 4, 1, true⟩
  ],
  [],
  [],
  [],
  [],
  [
  ⟨26216, 5, 5, 1, false⟩
  ],
  [],
  [],
  [
  ⟨26900, 3, 5, 0, false⟩, ⟨27028, 6, 5, 1, true⟩
  ],
  [],
  [],
  [],
  [
  ⟨27924, 4, 4, 0, false⟩
  ],
  [],
  [],
  [],
  [
  ⟨29076, 4, 3, 0, false⟩
  ],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [
  ⟨30996, 4, 5, 0, false⟩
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
  ⟨34408, 3, 1, 1, false⟩, ⟨34536, 4, 5, 0, true⟩
  ],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [
  ⟨36456, 4, 3, 0, true⟩
  ],
  [],
  [],
  [],
  [
  ⟨37480, 3, 3, 1, false⟩, ⟨37608, 4, 4, 0, true⟩
  ],
  [],
  [],
  [],
  [
  ⟨38440, 3, 5, 1, false⟩, ⟨38504, 6, 5, 1, false⟩
  ],
  [],
  [],
  [
  ⟨39316, 5, 5, 1, true⟩
  ],
  [],
  [],
  [],
  [],
  [
  ⟨40488, 4, 4, 1, false⟩
  ],
  [],
  [],
  [],
  [],
  [],
  [],
  [
  ⟨42388, 5, 4, 1, true⟩
  ],
  [],
  [],
  [],
  [
  ⟨43348, 5, 2, 1, true⟩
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
  ⟨45672, 4, 3, 1, false⟩
  ],
  [],
  [],
  [],
  [
  ⟨46632, 4, 5, 1, false⟩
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
  [],
  [],
  [],
  [],
]

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourteenPureOrbitData
