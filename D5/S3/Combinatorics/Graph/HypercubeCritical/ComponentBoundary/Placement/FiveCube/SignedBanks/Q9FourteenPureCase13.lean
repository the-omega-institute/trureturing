import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPureAlignedReplay

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourteenPureCase13

open Finset
open Q9MonochromaticProfiles (Mask)

def layout : Bool → Finset Mask
  | false => {0, 2, 3, 6, 10, 12, 14, 15}
  | true => {0, 1, 3, 4, 5, 7, 8, 9, 11, 13}

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
replay_fourteen_pure inputSatisfied impossible layout from
  (include_str "../../../../../../../../../Evidence/D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9FourteenPureCase13Aligned.result.json")

#print axioms impossible

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourteenPureCase13
