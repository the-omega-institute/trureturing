/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/Catalogue/CatalogueRows12
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/Catalogue/CatalogueRows12
   mirror-E: none(waiver:deficit-eight-mathematical-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.paper_deficit_eight; instance=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.eightCatalogue
   digest: Checked connected representatives and their weights form the catalogue for edge deficit eight. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.Catalogue.EightCatalogueRow

namespace AndresRezan.ConnectedCensus
open SimpleGraph
open scoped BigOperators

def rows12 : List Entry := [
  ⟨5, [(0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 4), (3, 4)]⟩,
  ⟨6, [(0, 4), (0, 5), (1, 3), (1, 5), (2, 3), (2, 4)]⟩,
  ⟨6, [(0, 5), (1, 5), (2, 3), (2, 4), (3, 5), (4, 5)]⟩,
  ⟨6, [(0, 5), (1, 4), (2, 4), (2, 5), (3, 4), (3, 5)]⟩,
  ⟨6, [(0, 3), (0, 4), (1, 4), (1, 5), (2, 3), (2, 5), (3, 5), (4, 5)]⟩,
  ⟨6, [(0, 3), (0, 5), (1, 2), (1, 4), (2, 4), (2, 5), (3, 4), (3, 5)]⟩]

def tags12 : List (ℕ × ℕ) := [(5, 6144), (6, 384), (6, 4304), (6, 1168), (6, 5312), (6, 2176)]

def weights12 : List (ℕ × ℕ) := [(8, 5), (6, 6), (6, 6), (6, 6), (8, 6), (8, 6)]

end AndresRezan.ConnectedCensus
