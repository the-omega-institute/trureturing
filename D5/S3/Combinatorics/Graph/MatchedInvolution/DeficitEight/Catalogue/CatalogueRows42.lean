/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/Catalogue/CatalogueRows42
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/Catalogue/CatalogueRows42
   mirror-E: none(waiver:deficit-eight-mathematical-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.paper_deficit_eight; instance=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/Catalogue/CatalogueRows42.tags_eq42
   digest: Checked connected representatives and their weights form the catalogue for edge deficit eight. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.Catalogue.CatalogueWeightChecks

namespace AndresRezan.ConnectedCensus
open SimpleGraph
open scoped BigOperators

private theorem localFlag42 : localFast ([(0, 7), (1, 7), (2, 7), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)] : Labels 8) = true := by
  exact localFast_of_compact_witness ([(0, 7), (1, 7), (2, 7), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)] : Labels 8) [1, 0, 3, 2, 4, 6, 5, 7] (by decide +kernel)

private theorem weightFlag42 : entryWeight ⟨8, [(0, 7), (1, 7), (2, 7), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)]⟩ = (8, 8) := by
  exact entryWeight_of_local_true ([(0, 7), (1, 7), (2, 7), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)] : Labels 8) localFlag42 (edgeCount_of_oriented [(0, 7), (1, 7), (2, 7), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)] (by decide +kernel) (by decide +kernel))

private theorem localFlag43 : localFast ([(0, 3), (1, 2), (2, 5), (3, 4), (4, 7), (5, 6), (6, 8), (7, 8)] : Labels 9) = true := by
  exact localFast_of_compact_witness ([(0, 3), (1, 2), (2, 5), (3, 4), (4, 7), (5, 6), (6, 8), (7, 8)] : Labels 9) [1, 0, 3, 2, 5, 4, 7, 6, 8] (by decide +kernel)

private theorem weightFlag43 : entryWeight ⟨9, [(0, 3), (1, 2), (2, 5), (3, 4), (4, 7), (5, 6), (6, 8), (7, 8)]⟩ = (8, 9) := by
  exact entryWeight_of_local_true ([(0, 3), (1, 2), (2, 5), (3, 4), (4, 7), (5, 6), (6, 8), (7, 8)] : Labels 9) localFlag43 (edgeCount_of_oriented [(0, 3), (1, 2), (2, 5), (3, 4), (4, 7), (5, 6), (6, 8), (7, 8)] (by decide +kernel) (by decide +kernel))

private theorem localFlag44 : localFast ([(0, 5), (1, 4), (2, 8), (3, 7), (4, 8), (5, 7), (6, 7), (6, 8)] : Labels 9) = true := by
  exact localFast_of_compact_witness ([(0, 5), (1, 4), (2, 8), (3, 7), (4, 8), (5, 7), (6, 7), (6, 8)] : Labels 9) [1, 0, 3, 2, 5, 4, 6, 8, 7] (by decide +kernel)

private theorem weightFlag44 : entryWeight ⟨9, [(0, 5), (1, 4), (2, 8), (3, 7), (4, 8), (5, 7), (6, 7), (6, 8)]⟩ = (8, 9) := by
  exact entryWeight_of_local_true ([(0, 5), (1, 4), (2, 8), (3, 7), (4, 8), (5, 7), (6, 7), (6, 8)] : Labels 9) localFlag44 (edgeCount_of_oriented [(0, 5), (1, 4), (2, 8), (3, 7), (4, 8), (5, 7), (6, 7), (6, 8)] (by decide +kernel) (by decide +kernel))

private theorem localFlag45 : localFast ([(0, 7), (1, 6), (2, 5), (3, 4), (4, 8), (5, 8), (6, 8), (7, 8)] : Labels 9) = true := by
  exact localFast_of_compact_witness ([(0, 7), (1, 6), (2, 5), (3, 4), (4, 8), (5, 8), (6, 8), (7, 8)] : Labels 9) [1, 0, 3, 2, 5, 4, 7, 6, 8] (by decide +kernel)

private theorem weightFlag45 : entryWeight ⟨9, [(0, 7), (1, 6), (2, 5), (3, 4), (4, 8), (5, 8), (6, 8), (7, 8)]⟩ = (8, 9) := by
  exact entryWeight_of_local_true ([(0, 7), (1, 6), (2, 5), (3, 4), (4, 8), (5, 8), (6, 8), (7, 8)] : Labels 9) localFlag45 (edgeCount_of_oriented [(0, 7), (1, 6), (2, 5), (3, 4), (4, 8), (5, 8), (6, 8), (7, 8)] (by decide +kernel) (by decide +kernel))

private theorem localFlag46 : localFast ([(0, 5), (1, 4), (2, 8), (3, 8), (4, 7), (5, 6), (6, 8), (7, 8)] : Labels 9) = true := by
  exact localFast_of_compact_witness ([(0, 5), (1, 4), (2, 8), (3, 8), (4, 7), (5, 6), (6, 8), (7, 8)] : Labels 9) [1, 0, 3, 2, 5, 4, 7, 6, 8] (by decide +kernel)

private theorem weightFlag46 : entryWeight ⟨9, [(0, 5), (1, 4), (2, 8), (3, 8), (4, 7), (5, 6), (6, 8), (7, 8)]⟩ = (8, 9) := by
  exact entryWeight_of_local_true ([(0, 5), (1, 4), (2, 8), (3, 8), (4, 7), (5, 6), (6, 8), (7, 8)] : Labels 9) localFlag46 (edgeCount_of_oriented [(0, 5), (1, 4), (2, 8), (3, 8), (4, 7), (5, 6), (6, 8), (7, 8)] (by decide +kernel) (by decide +kernel))

private theorem localFlag47 : localFast ([(0, 8), (1, 8), (2, 7), (3, 7), (4, 5), (4, 6), (5, 8), (6, 7)] : Labels 9) = true := by
  exact localFast_of_compact_witness ([(0, 8), (1, 8), (2, 7), (3, 7), (4, 5), (4, 6), (5, 8), (6, 7)] : Labels 9) [2, 3, 0, 1, 4, 6, 5, 8, 7] (by decide +kernel)

private theorem weightFlag47 : entryWeight ⟨9, [(0, 8), (1, 8), (2, 7), (3, 7), (4, 5), (4, 6), (5, 8), (6, 7)]⟩ = (8, 9) := by
  exact entryWeight_of_local_true ([(0, 8), (1, 8), (2, 7), (3, 7), (4, 5), (4, 6), (5, 8), (6, 7)] : Labels 9) localFlag47 (edgeCount_of_oriented [(0, 8), (1, 8), (2, 7), (3, 7), (4, 5), (4, 6), (5, 8), (6, 7)] (by decide +kernel) (by decide +kernel))

def rows42 : List Entry := [
  ⟨8, [(0, 7), (1, 7), (2, 7), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)]⟩,
  ⟨9, [(0, 3), (1, 2), (2, 5), (3, 4), (4, 7), (5, 6), (6, 8), (7, 8)]⟩,
  ⟨9, [(0, 5), (1, 4), (2, 8), (3, 7), (4, 8), (5, 7), (6, 7), (6, 8)]⟩,
  ⟨9, [(0, 7), (1, 6), (2, 5), (3, 4), (4, 8), (5, 8), (6, 8), (7, 8)]⟩,
  ⟨9, [(0, 5), (1, 4), (2, 8), (3, 8), (4, 7), (5, 6), (6, 8), (7, 8)]⟩,
  ⟨9, [(0, 8), (1, 8), (2, 7), (3, 7), (4, 5), (4, 6), (5, 8), (6, 7)]⟩]

def tags42 : List (ℕ × ℕ) := [(8, 262368), (9, 464), (9, 1248), (9, 4384), (9, 4384), (9, 1248)]

def weights42 : List (ℕ × ℕ) := [(8, 8), (8, 9), (8, 9), (8, 9), (8, 9), (8, 9)]

theorem tags_eq42 : rows42.map degreeTag = tags42 := by rw [degreeTag_eq_by_list]; decide +kernel

theorem weights_eq42 : rows42.map entryWeight = weights42 := by
  simp only [rows42, weights42, List.map_cons, List.map_nil, weightFlag42, weightFlag43, weightFlag44, weightFlag45, weightFlag46, weightFlag47]

end AndresRezan.ConnectedCensus
