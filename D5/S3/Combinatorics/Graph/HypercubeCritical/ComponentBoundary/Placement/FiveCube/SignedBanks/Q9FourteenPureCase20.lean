import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPureAlignedReplay

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourteenPureCase20

open Finset
open Q9MonochromaticProfiles (Mask)

def layout : Bool → Finset Mask
  | false => {0, 1, 3, 4, 5, 7, 10, 13, 14}
  | true => {0, 2, 3, 6, 8, 9, 11, 12, 15}

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
replay_fourteen_pure inputSatisfied impossible layout from
  (include_str "../../../../../../../../../Evidence/D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9FourteenPureCase20Aligned.result.json")

#print axioms impossible

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourteenPureCase20
