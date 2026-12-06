/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/Catalogue/CatalogueRows36
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/Catalogue/CatalogueRows36
   mirror-E: none(waiver:deficit-eight-mathematical-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.paper_deficit_eight; instance=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.eightCatalogue
   digest: Checked connected representatives and their weights form the catalogue for edge deficit eight. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.Catalogue.CatalogueWeightChecks

namespace AndresRezan.ConnectedCensus
open SimpleGraph
open scoped BigOperators

def rows36 : List Entry := [
  ⟨8, [(0, 7), (1, 6), (2, 5), (3, 4), (4, 6), (4, 7), (5, 6), (5, 7)]⟩,
  ⟨8, [(0, 3), (1, 2), (2, 7), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)]⟩,
  ⟨8, [(0, 7), (1, 6), (2, 3), (2, 4), (3, 7), (4, 6), (5, 6), (5, 7)]⟩,
  ⟨8, [(0, 7), (1, 7), (2, 3), (2, 4), (3, 6), (4, 5), (5, 7), (6, 7)]⟩,
  ⟨8, [(0, 6), (1, 5), (2, 7), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)]⟩,
  ⟨8, [(0, 7), (1, 7), (2, 6), (3, 6), (4, 6), (4, 7), (5, 6), (5, 7)]⟩]

def tags36 : List (ℕ × ℕ) := [(8, 2080), (8, 4432), (8, 1296), (8, 4432), (8, 5216), (8, 8352)]

def weights36 : List (ℕ × ℕ) := [(8, 8), (8, 8), (8, 8), (8, 8), (8, 8), (8, 8)]

end AndresRezan.ConnectedCensus
