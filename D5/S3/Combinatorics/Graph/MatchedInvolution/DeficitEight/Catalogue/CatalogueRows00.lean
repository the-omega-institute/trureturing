/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/Catalogue/CatalogueRows00
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/Catalogue/CatalogueRows00
   mirror-E: none(waiver:deficit-eight-mathematical-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.paper_deficit_eight; instance=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.eightCatalogue
   digest: Checked connected representatives and their weights form the catalogue for edge deficit eight. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.Catalogue.EightCatalogueRow

namespace AndresRezan.ConnectedCensus
open SimpleGraph
open scoped BigOperators

def rows0 : List Entry := [
  ⟨2, [(0, 1)]⟩,
  ⟨3, [(0, 2), (1, 2)]⟩,
  ⟨3, [(0, 1), (0, 2), (1, 2)]⟩,
  ⟨4, [(0, 3), (1, 2), (2, 3)]⟩,
  ⟨4, [(0, 3), (1, 3), (2, 3)]⟩,
  ⟨4, [(0, 2), (0, 3), (1, 2), (1, 3)]⟩]

def tags0 : List (ℕ × ℕ) := [(2, 16), (3, 80), (3, 192), (4, 144), (4, 536), (4, 256)]

def weights0 : List (ℕ × ℕ) := [(2, 4), (2, 3), (6, 6), (6, 8), (6, 8), (4, 4)]

end AndresRezan.ConnectedCensus
