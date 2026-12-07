/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/Catalogue/CatalogueRows24
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/Catalogue/CatalogueRows24
   mirror-E: none(waiver:deficit-eight-mathematical-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.paper_deficit_eight; instance=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.eightCatalogue
   digest: Checked connected representatives and their weights form the catalogue for edge deficit eight. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.Catalogue.EightCatalogueRow

namespace AndresRezan.ConnectedCensus
open SimpleGraph
open scoped BigOperators

def rows24 : List Entry := [
  ⟨7, [(0, 1), (0, 6), (1, 6), (2, 3), (2, 5), (3, 5), (4, 5), (4, 6)]⟩,
  ⟨7, [(0, 3), (0, 6), (1, 2), (1, 6), (2, 5), (3, 5), (4, 5), (4, 6)]⟩,
  ⟨7, [(0, 1), (0, 2), (1, 6), (2, 5), (3, 5), (3, 6), (4, 5), (4, 6)]⟩,
  ⟨7, [(0, 4), (0, 5), (1, 2), (1, 3), (2, 6), (3, 6), (4, 6), (5, 6)]⟩,
  ⟨7, [(0, 4), (1, 3), (2, 5), (2, 6), (3, 5), (3, 6), (4, 5), (4, 6)]⟩,
  ⟨7, [(0, 5), (1, 4), (2, 5), (2, 6), (3, 4), (3, 6), (4, 6), (5, 6)]⟩]

def tags24 : List (ℕ × ℕ) := [(7, 1344), (7, 1344), (7, 1344), (7, 4480), (7, 2128), (7, 5264)]

def weights24 : List (ℕ × ℕ) := [(8, 7), (8, 7), (8, 7), (8, 7), (8, 7), (8, 7)]

end AndresRezan.ConnectedCensus
