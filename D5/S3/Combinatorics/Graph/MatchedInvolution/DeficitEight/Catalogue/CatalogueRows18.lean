/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/Catalogue/CatalogueRows18
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/Catalogue/CatalogueRows18
   mirror-E: none(waiver:deficit-eight-mathematical-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.paper_deficit_eight; instance=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.eightCatalogue
   digest: Checked connected representatives and their weights form the catalogue for edge deficit eight. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.Catalogue.EightCatalogueRow

namespace AndresRezan.ConnectedCensus
open SimpleGraph
open scoped BigOperators

def rows18 : List Entry := [
  ⟨6, [(0, 4), (0, 5), (1, 2), (1, 3), (2, 4), (2, 5), (3, 4), (3, 5)]⟩,
  ⟨6, [(0, 4), (0, 5), (1, 4), (1, 5), (2, 4), (2, 5), (3, 4), (3, 5)]⟩,
  ⟨7, [(0, 3), (1, 2), (2, 5), (3, 4), (4, 6), (5, 6)]⟩,
  ⟨7, [(0, 5), (1, 4), (2, 6), (3, 6), (4, 6), (5, 6)]⟩,
  ⟨7, [(0, 6), (1, 6), (2, 5), (3, 5), (4, 5), (4, 6)]⟩,
  ⟨7, [(0, 6), (1, 6), (2, 6), (3, 6), (4, 6), (5, 6)]⟩]

def tags18 : List (ℕ × ℕ) := [(6, 2176), (6, 8448), (7, 336), (7, 4256), (7, 1120), (7, 262192)]

def weights18 : List (ℕ × ℕ) := [(8, 6), (8, 6), (6, 7), (6, 7), (6, 7), (6, 7)]

end AndresRezan.ConnectedCensus
