/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/FourteenPureOrbitTable/Sector9
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Orbit witness data and exact exterior modular row inputs. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.FourteenPureOrbitTable.Types

/-! Orbit witnesses and modular obstructions for sector 9. -/

set_option autoImplicit false
set_option maxRecDepth 10000

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourteenPureOrbitData

open Q9MonochromaticProfiles (Mask)

def references9 : Array Reference := #[
  .modular 830 [⟨false, 1, [(0, 1), (6, 1), (10, 2)]⟩, ⟨true, 14, [(3, 1), (5, 1), (15, 1)]⟩],
  .modular 2462 [⟨false, 4, [(0, 1), (9, 2), (10, 1)]⟩],
  .modular 2454 [⟨false, 1, [(0, 1), (3, 1), (5, 2), (9, 1)]⟩, ⟨true, 3, [(1, 1), (2, 1), (7, 1), (11, 2)]⟩],
  .modular 24678 [⟨false, 1, [(0, 2), (3, 2)]⟩, ⟨true, 3, [(1, 2), (2, 2), (13, 2), (14, 2)]⟩],
  .modular 5736 [⟨false, 3, [(1, 1), (2, 1), (7, 1), (11, 2)]⟩, ⟨true, 1, [(0, 1), (3, 1), (5, 2), (9, 1)]⟩],
  .modular 7334 [⟨false, 1, [(0, 2), (3, 1), (6, 2), (9, 1)]⟩, ⟨true, 3, [(2, 2), (7, 2)]⟩]]

def blocks9 : Array (List Witness) := #[
  [],
  [],
  [],
  [
  ⟨830, 0, 5, 15, true⟩
  ],
  [],
  [
  ⟨1374, 0, 11, 15, true⟩
  ],
  [
  ⟨1646, 1, 7, 15, true⟩
  ],
  [],
  [],
  [
  ⟨2454, 2, 7, 0, false⟩, ⟨2462, 1, 7, 0, false⟩
  ],
  [],
  [
  ⟨2992, 3, 23, 15, false⟩
  ],
  [],
  [
  ⟨3536, 3, 23, 0, false⟩
  ],
  [
  ⟨3816, 1, 23, 0, true⟩
  ],
  [],
  [],
  [
  ⟨4470, 0, 17, 15, true⟩
  ],
  [
  ⟨4730, 1, 13, 15, true⟩
  ],
  [],
  [
  ⟨5244, 1, 15, 15, true⟩
  ],
  [],
  [
  ⟨5736, 4, 23, 15, false⟩
  ],
  [
  ⟨5910, 0, 23, 15, true⟩, ⟨5930, 1, 19, 15, true⟩, ⟨5964, 1, 21, 15, true⟩, ⟨6000, 1, 23, 15, true⟩
  ],
  [],
  [],
  [
  ⟨6854, 5, 23, 0, true⟩
  ],
  [],
  [
  ⟨7334, 5, 23, 15, false⟩
  ],
  [],
  [],
  [],
  [],
  [
  ⟨8598, 2, 13, 0, false⟩, ⟨8630, 1, 13, 0, false⟩
  ],
  [],
  [
  ⟨9100, 3, 21, 15, false⟩
  ],
  [],
  [],
  [
  ⟨9938, 5, 21, 0, true⟩
  ],
  [],
  [
  ⟨10300, 3, 15, 15, false⟩
  ],
  [
  ⟨10518, 2, 19, 0, false⟩
  ],
  [],
  [
  ⟨11030, 1, 19, 0, false⟩
  ],
  [],
  [
  ⟨11618, 5, 19, 15, true⟩
  ],
  [],
  [],
  [],
  [
  ⟨12740, 3, 21, 0, false⟩
  ],
  [
  ⟨13032, 1, 21, 0, true⟩
  ],
  [],
  [
  ⟨13466, 5, 21, 15, false⟩
  ],
  [],
  [],
  [],
  [],
  [
  ⟨14666, 5, 19, 0, false⟩
  ],
  [],
  [],
  [
  ⟨15380, 3, 15, 0, false⟩
  ],
  [],
  [
  ⟨15912, 1, 15, 0, true⟩
  ],
  [],
  [],
  [
  ⟨16790, 2, 15, 0, false⟩, ⟨16854, 1, 15, 0, false⟩
  ],
  [],
  [],
  [],
  [
  ⟨17802, 3, 19, 15, false⟩
  ],
  [
  ⟨18100, 5, 19, 0, true⟩
  ],
  [],
  [
  ⟨18522, 3, 13, 15, false⟩
  ],
  [
  ⟨18710, 2, 21, 0, false⟩
  ],
  [],
  [
  ⟨19300, 5, 21, 15, true⟩
  ],
  [],
  [
  ⟨19734, 1, 21, 0, false⟩
  ],
  [],
  [],
  [],
  [
  ⟨20898, 3, 19, 0, false⟩
  ],
  [
  ⟨21148, 5, 19, 15, false⟩
  ],
  [],
  [
  ⟨21736, 1, 19, 0, true⟩
  ],
  [],
  [],
  [],
  [],
  [
  ⟨22828, 5, 21, 0, false⟩
  ],
  [
  ⟨23058, 3, 13, 0, false⟩
  ],
  [],
  [],
  [],
  [
  ⟨24136, 1, 13, 0, true⟩
  ],
  [],
  [
  ⟨24678, 3, 7, 15, false⟩
  ],
  [
  ⟨24854, 2, 23, 0, false⟩
  ],
  [],
  [
  ⟨25432, 5, 23, 15, true⟩
  ],
  [],
  [
  ⟨25912, 5, 23, 0, false⟩
  ],
  [
  ⟨26118, 3, 7, 0, false⟩
  ],
  [],
  [
  ⟨26758, 2, 23, 15, false⟩, ⟨26766, 1, 23, 15, false⟩, ⟨26770, 2, 21, 15, false⟩, ⟨26772, 2, 19, 15, false⟩,
  ⟨26802, 1, 21, 15, false⟩, ⟨26836, 1, 19, 15, false⟩, ⟨26856, 0, 23, 15, false⟩
  ],
  [
  ⟨27010, 2, 15, 15, false⟩, ⟨27012, 2, 13, 15, false⟩, ⟨27024, 2, 7, 15, false⟩
  ],
  [],
  [
  ⟨27522, 1, 15, 15, false⟩
  ],
  [],
  [
  ⟨28036, 1, 13, 15, false⟩
  ],
  [
  ⟨28296, 0, 17, 15, false⟩
  ],
  [],
  [],
  [
  ⟨28950, 1, 23, 0, false⟩
  ],
  [],
  [],
  [],
  [],
  [
  ⟨30304, 1, 7, 0, true⟩
  ],
  [],
  [],
  [
  ⟨31120, 1, 7, 15, false⟩
  ],
  [
  ⟨31392, 0, 11, 15, false⟩
  ],
  [],
  [
  ⟨31936, 0, 5, 15, false⟩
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
