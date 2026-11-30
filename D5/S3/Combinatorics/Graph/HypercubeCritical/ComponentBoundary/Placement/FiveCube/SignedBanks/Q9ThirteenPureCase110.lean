import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPureAlignedReplay

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ThirteenPureCase110

open Finset
open Q9MonochromaticProfiles (Mask)

def layout : Bool → Finset Mask
  | false => {0, 1, 2, 4, 8, 12, 13, 14}
  | true => {0, 1, 2, 3, 5, 6, 7, 9, 10, 11, 15}

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
replay_fourteen_pure inputSatisfied impossible layout from
  (include_str "../../../../../../../../../Evidence/D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9ThirteenPureCase110.result.json")

#print axioms impossible

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ThirteenPureCase110
