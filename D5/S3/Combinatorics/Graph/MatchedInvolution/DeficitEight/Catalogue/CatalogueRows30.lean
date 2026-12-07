/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/Catalogue/CatalogueRows30
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/Catalogue/CatalogueRows30
   mirror-E: none(waiver:deficit-eight-mathematical-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.paper_deficit_eight; instance=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.eightCatalogue
   digest: Checked connected representatives and their weights form the catalogue for edge deficit eight. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.Catalogue.CatalogueWeightChecks

namespace AndresRezan.ConnectedCensus
open SimpleGraph
open scoped BigOperators

def rows30 : List Entry := [
  ⟨7, [(0, 6), (1, 6), (2, 4), (2, 5), (3, 4), (3, 5), (4, 6), (5, 6)]⟩,
  ⟨7, [(0, 6), (1, 6), (2, 5), (2, 6), (3, 4), (3, 6), (4, 6), (5, 6)]⟩,
  ⟨7, [(0, 6), (1, 5), (2, 5), (2, 6), (3, 5), (3, 6), (4, 5), (4, 6)]⟩,
  ⟨8, [(0, 6), (0, 7), (1, 5), (1, 7), (2, 4), (2, 6), (3, 4), (3, 5)]⟩,
  ⟨8, [(0, 7), (1, 6), (2, 5), (2, 7), (3, 4), (3, 7), (4, 6), (5, 6)]⟩,
  ⟨8, [(0, 3), (1, 2), (2, 7), (3, 6), (4, 6), (4, 7), (5, 6), (5, 7)]⟩]

def tags30 : List (ℕ × ℕ) := [(7, 5264), (7, 262416), (7, 8400), (8, 512), (8, 1296), (8, 1296)]

def weights30 : List (ℕ × ℕ) := [(8, 7), (8, 7), (8, 7), (8, 8), (8, 8), (8, 8)]

end AndresRezan.ConnectedCensus
