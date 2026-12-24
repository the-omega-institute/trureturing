/- GID: D5/S3/Combinatorics/Graph/MutualVisibility/CompleteMobileFivePoint/RepresentativeEdges
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:formal-unit-only)
   anchors: []
   utility: none
   digest: Shared edge list for the third five-point representative. -/

import D5.S3.Combinatorics.Graph.MutualVisibility.SegmentDisjointnessComparison.VisibilityCertificate

namespace CompleteMobileFivePoint

/-- Segment disjointness edges for the representative with four hull points. -/
def edgesC : List (FivePointVisibility.V × FivePointVisibility.V) :=
  [(0, 7), (0, 8), (0, 9), (1, 9), (2, 4), (2, 6), (2, 8), (3, 4), (3, 5), (3, 7), (4, 9), (6, 7)]

end CompleteMobileFivePoint
