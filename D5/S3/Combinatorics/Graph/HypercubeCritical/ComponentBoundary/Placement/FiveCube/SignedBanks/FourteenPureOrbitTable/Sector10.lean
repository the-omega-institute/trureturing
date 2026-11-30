/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/FourteenPureOrbitTable/Sector10
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Orbit witness data and exact exterior modular row inputs. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.FourteenPureOrbitTable.Types

/-! Orbit witnesses and modular obstructions for sector 10. -/

set_option autoImplicit false
set_option maxRecDepth 10000

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourteenPureOrbitData

open Q9MonochromaticProfiles (Mask)

def references10 : Array Reference := #[
  .modular 4382 [⟨false, 1, [(0, 1), (5, 1), (6, 2), (9, 1)]⟩],
  .modular 1640 [⟨false, 3, [(1, 1), (2, 1), (7, 1), (11, 2)]⟩, ⟨true, 1, [(0, 1), (3, 1), (5, 2), (9, 1)]⟩],
  .modular 1646 [⟨false, 15, [(4, 1), (7, 1), (8, 1), (11, 1), (13, 2)]⟩],
  .modular 2150 [⟨true, 15, [(1, 2), (2, 2), (11, 1)]⟩],
  .modular 2278 [⟨false, 7, [(0, 1), (3, 1), (9, 1)]⟩, ⟨true, 3, [(1, 1), (2, 1), (7, 1), (11, 2)]⟩],
  .modular 29734 [⟨false, 1, [(0, 2), (3, 2)]⟩, ⟨true, 3, [(1, 2), (2, 2), (13, 2), (14, 1)]⟩],
  .modular 21672 [⟨true, 2, [(0, 2), (5, 2), (12, 2)]⟩],
  .modular 5736 [⟨false, 3, [(1, 1), (2, 1), (7, 1), (11, 2)]⟩, ⟨true, 1, [(0, 1), (3, 1), (5, 2), (9, 1)]⟩],
  .modular 21038 [⟨false, 1, [(0, 1), (6, 1), (10, 2)]⟩, ⟨true, 7, [(0, 1), (5, 1), (12, 1)]⟩],
  .modular 24590 [⟨false, 1, [(5, 1), (9, 2)]⟩],
  .modular 24862 [⟨false, 1, [(0, 1), (6, 1), (10, 2)]⟩, ⟨true, 12, [(1, 1), (2, 2), (4, 2), (13, 1), (14, 2)]⟩],
  .modular 7334 [⟨false, 1, [(0, 2), (3, 1), (6, 2), (9, 1)]⟩, ⟨true, 3, [(1, 1), (2, 1), (7, 1), (11, 2)]⟩],
  .modular 26728 [⟨false, 15, [(1, 1), (2, 1), (7, 1)]⟩, ⟨true, 8, [(0, 2), (3, 2), (5, 1)]⟩],
  .modular 26758 [⟨false, 1, [(0, 1), (3, 1), (5, 2), (9, 1)]⟩, ⟨true, 3, [(1, 1), (2, 1), (7, 1), (11, 2)]⟩]]

def blocks10 : Array (List Witness) := #[
  [],
  [],
  [],
  [
  ⟨854, 0, 19, 0, false⟩
  ],
  [],
  [
  ⟨1334, 0, 21, 0, false⟩
  ],
  [
  ⟨1640, 1, 7, 0, false⟩, ⟨1646, 2, 7, 0, false⟩, ⟨1670, 3, 7, 0, false⟩
  ],
  [],
  [
  ⟨2150, 3, 6, 0, false⟩, ⟨2278, 4, 6, 0, false⟩
  ],
  [],
  [],
  [
  ⟨3032, 5, 22, 0, false⟩
  ],
  [],
  [
  ⟨3512, 5, 23, 0, false⟩
  ],
  [
  ⟨3718, 4, 7, 0, false⟩, ⟨3808, 6, 20, 0, false⟩
  ],
  [],
  [],
  [
  ⟨4382, 0, 23, 0, false⟩
  ],
  [
  ⟨4712, 1, 13, 0, false⟩, ⟨4730, 2, 13, 0, false⟩, ⟨4754, 3, 13, 0, false⟩
  ],
  [],
  [
  ⟨5224, 1, 15, 0, false⟩, ⟨5244, 2, 15, 0, false⟩, ⟨5268, 3, 15, 0, false⟩
  ],
  [],
  [
  ⟨5672, 1, 19, 0, false⟩, ⟨5704, 1, 21, 0, false⟩, ⟨5728, 1, 23, 0, false⟩, ⟨5736, 7, 23, 0, false⟩
  ],
  [
  ⟨5930, 2, 19, 0, false⟩, ⟨5964, 2, 21, 0, false⟩, ⟨6000, 2, 23, 0, false⟩, ⟨6040, 8, 23, 0, false⟩,
  ⟨6052, 8, 21, 0, false⟩, ⟨6082, 8, 19, 0, false⟩
  ],
  [],
  [
  ⟨6434, 3, 19, 0, false⟩, ⟨6468, 3, 21, 0, false⟩, ⟨6520, 8, 17, 0, false⟩, ⟨6544, 9, 23, 0, false⟩,
  ⟨6550, 10, 23, 0, false⟩
  ],
  [
  ⟨6772, 8, 15, 0, false⟩, ⟨6854, 11, 23, 0, true⟩
  ],
  [],
  [
  ⟨7282, 8, 13, 0, false⟩, ⟨7334, 11, 22, 0, true⟩
  ],
  [],
  [
  ⟨7904, 10, 7, 0, true⟩
  ],
  [],
  [
  ⟨8282, 3, 12, 0, false⟩, ⟨8410, 4, 12, 0, false⟩
  ],
  [],
  [],
  [
  ⟨9188, 5, 20, 0, false⟩
  ],
  [],
  [
  ⟨9482, 3, 18, 0, false⟩, ⟨9552, 3, 23, 0, false⟩, ⟨9580, 8, 11, 0, false⟩, ⟨9604, 9, 21, 0, false⟩,
  ⟨9622, 10, 21, 0, false⟩
  ],
  [
  ⟨9820, 8, 9, 0, false⟩, ⟨9938, 11, 21, 0, true⟩
  ],
  [],
  [
  ⟨10324, 9, 15, 0, false⟩
  ],
  [
  ⟨10582, 10, 15, 0, false⟩
  ],
  [],
  [],
  [],
  [
  ⟨11530, 4, 18, 0, false⟩, ⟨11618, 11, 18, 0, false⟩, ⟨11728, 8, 1, 0, true⟩
  ],
  [
  ⟨11828, 5, 19, 0, true⟩
  ],
  [],
  [],
  [
  ⟨12716, 5, 21, 0, false⟩
  ],
  [
  ⟨12946, 4, 13, 0, false⟩, ⟨13000, 6, 22, 0, false⟩
  ],
  [],
  [
  ⟨13390, 8, 7, 0, false⟩, ⟨13466, 11, 20, 0, true⟩
  ],
  [],
  [
  ⟨14024, 10, 13, 0, true⟩
  ],
  [],
  [],
  [
  ⟨14626, 4, 19, 0, false⟩, ⟨14666, 11, 19, 0, false⟩, ⟨14788, 8, 3, 0, true⟩
  ],
  [
  ⟨14876, 5, 18, 0, true⟩
  ],
  [],
  [
  ⟨15400, 6, 16, 0, false⟩, ⟨15464, 10, 19, 0, true⟩, ⟨15508, 8, 5, 0, true⟩, ⟨15552, 12, 23, 0, false⟩
  ],
  [],
  [],
  [],
  [
  ⟨16444, 3, 14, 0, false⟩, ⟨16572, 4, 14, 0, false⟩
  ],
  [],
  [],
  [
  ⟨17164, 3, 20, 0, false⟩, ⟨17200, 3, 22, 0, false⟩, ⟨17258, 8, 5, 0, false⟩, ⟨17282, 9, 19, 0, false⟩,
  ⟨17302, 10, 19, 0, false⟩
  ],
  [],
  [
  ⟨17890, 5, 18, 0, false⟩
  ],
  [
  ⟨17978, 8, 3, 0, false⟩, ⟨18100, 11, 19, 0, true⟩
  ],
  [],
  [
  ⟨18482, 9, 13, 0, false⟩
  ],
  [
  ⟨18742, 10, 13, 0, false⟩
  ],
  [],
  [
  ⟨19212, 4, 20, 0, false⟩, ⟨19300, 11, 20, 0, false⟩, ⟨19376, 8, 7, 0, true⟩
  ],
  [],
  [],
  [
  ⟨20050, 5, 21, 0, true⟩
  ],
  [],
  [],
  [
  ⟨20938, 5, 19, 0, false⟩
  ],
  [
  ⟨21038, 8, 1, 0, false⟩, ⟨21148, 11, 18, 0, true⟩
  ],
  [],
  [
  ⟨21652, 4, 15, 0, false⟩, ⟨21672, 6, 23, 0, false⟩
  ],
  [],
  [
  ⟨22184, 10, 15, 0, true⟩
  ],
  [],
  [],
  [
  ⟨22828, 11, 21, 0, false⟩, ⟨22852, 4, 21, 0, false⟩, ⟨22946, 8, 9, 0, true⟩
  ],
  [
  ⟨23112, 6, 17, 0, false⟩, ⟨23144, 10, 21, 0, true⟩, ⟨23186, 8, 11, 0, true⟩, ⟨23200, 12, 22, 0, false⟩
  ],
  [],
  [
  ⟨23578, 5, 20, 0, true⟩
  ],
  [],
  [],
  [],
  [
  ⟨24590, 9, 7, 0, false⟩
  ],
  [
  ⟨24862, 10, 7, 0, false⟩
  ],
  [],
  [
  ⟨25392, 4, 22, 0, false⟩, ⟨25432, 11, 22, 0, false⟩, ⟨25484, 8, 13, 0, true⟩
  ],
  [],
  [
  ⟨25912, 11, 23, 0, false⟩, ⟨25936, 4, 23, 0, false⟩, ⟨25994, 8, 15, 0, true⟩
  ],
  [
  ⟨26208, 6, 11, 0, false⟩, ⟨26216, 10, 23, 0, true⟩, ⟨26246, 8, 17, 0, true⟩, ⟨26248, 12, 20, 0, false⟩
  ],
  [],
  [
  ⟨26684, 8, 19, 0, true⟩, ⟨26714, 8, 21, 0, true⟩, ⟨26726, 8, 23, 0, true⟩, ⟨26728, 12, 14, 0, false⟩,
  ⟨26758, 13, 7, 0, false⟩, ⟨26766, 2, 23, 0, true⟩, ⟨26770, 13, 13, 0, false⟩, ⟨26772, 13, 15, 0, false⟩,
  ⟨26802, 2, 21, 0, true⟩, ⟨26836, 2, 19, 0, true⟩
  ],
  [
  ⟨27010, 13, 19, 0, false⟩, ⟨27012, 13, 21, 0, false⟩, ⟨27024, 13, 23, 0, false⟩
  ],
  [],
  [
  ⟨27522, 2, 15, 0, true⟩
  ],
  [],
  [
  ⟨28036, 2, 13, 0, true⟩
  ],
  [],
  [],
  [],
  [],
  [
  ⟨29254, 5, 23, 0, true⟩
  ],
  [],
  [
  ⟨29734, 5, 22, 0, true⟩
  ],
  [],
  [],
  [],
  [],
  [
  ⟨31120, 2, 7, 0, true⟩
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
  [],
  [],
  [],
]

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourteenPureOrbitData
