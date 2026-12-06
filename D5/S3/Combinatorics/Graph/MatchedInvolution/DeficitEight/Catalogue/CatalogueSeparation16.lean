/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/Catalogue/CatalogueSeparation16
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/Catalogue/CatalogueSeparation16
   mirror-E: none(waiver:deficit-eight-mathematical-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.paper_deficit_eight; instance=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/Catalogue/CatalogueSeparation16.separation16
   digest: Degree invariance and checked finite isomorphism search separate the catalogue representatives. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.Catalogue.EightCatalogueSeparation

namespace AndresRezan.ConnectedCensus
open SimpleGraph
open scoped BigOperators

def separationIndices16 : List ℕ := [16, 17, 18, 19]

theorem separation16 :
    separationIndices16.all (fun i => (List.range entries.length).all (separate i)) = true :=
  by decide +kernel

end AndresRezan.ConnectedCensus
