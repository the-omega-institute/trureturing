import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPureAlignedReplay

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourteenPureCase16

open Finset
open Q9MonochromaticProfiles (Mask)

def layout : Bool → Finset Mask
  | false => {0, 1, 3, 4, 7, 8, 11}
  | true => {0, 2, 3, 5, 6, 9, 10, 12, 13, 14, 15}

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
replay_fourteen_pure inputSatisfied impossible layout from
  (include_str "../../../../../../../../../Evidence/D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9FourteenPureCase16Aligned.result.json")

#print axioms impossible

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourteenPureCase16
