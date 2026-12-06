/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/Catalogue/CatalogueRows06
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/Catalogue/CatalogueRows06
   mirror-E: none(waiver:deficit-eight-mathematical-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.paper_deficit_eight; instance=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.eightCatalogue
   digest: Checked connected representatives and their weights form the catalogue for edge deficit eight. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.Catalogue.EightCatalogueRow

namespace AndresRezan.ConnectedCensus
open SimpleGraph
open scoped BigOperators

def rows6 : List Entry := [
  ⟨4, [(0, 3), (1, 2), (1, 3), (2, 3)]⟩,
  ⟨5, [(0, 3), (1, 2), (2, 4), (3, 4)]⟩,
  ⟨5, [(0, 3), (1, 4), (2, 4), (3, 4)]⟩,
  ⟨5, [(0, 4), (1, 4), (2, 4), (3, 4)]⟩,
  ⟨5, [(0, 3), (0, 4), (1, 3), (1, 4), (2, 3), (2, 4)]⟩,
  ⟨5, [(0, 3), (0, 4), (1, 2), (1, 4), (2, 4), (3, 4)]⟩]

def tags6 : List (ℕ × ℕ) := [(4, 648), (5, 208), (5, 600), (5, 4128), (5, 1216), (5, 4352)]

def weights6 : List (ℕ × ℕ) := [(8, 8), (4, 5), (8, 10), (4, 5), (6, 5), (6, 5)]

end AndresRezan.ConnectedCensus
