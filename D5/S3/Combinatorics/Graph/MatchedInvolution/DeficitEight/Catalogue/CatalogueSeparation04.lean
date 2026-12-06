/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/Catalogue/CatalogueSeparation04
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/Catalogue/CatalogueSeparation04
   mirror-E: none(waiver:deficit-eight-mathematical-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.paper_deficit_eight; instance=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/Catalogue/CatalogueSeparation04.separation4
   digest: Degree invariance and checked finite isomorphism search separate the catalogue representatives. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.Catalogue.EightCatalogueSeparation

namespace AndresRezan.ConnectedCensus
open SimpleGraph
open scoped BigOperators

def separationIndices4 : List ℕ := [4, 5, 6, 7]

theorem separation4 :
    separationIndices4.all (fun i => (List.range entries.length).all (separate i)) = true :=
  by decide +kernel

end AndresRezan.ConnectedCensus
