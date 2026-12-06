/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/Catalogue/CatalogueRows36
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/Catalogue/CatalogueRows36
   mirror-E: none(waiver:deficit-eight-mathematical-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.paper_deficit_eight; instance=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/Catalogue/CatalogueRows36.tags_eq36
   digest: Checked connected representatives and their weights form the catalogue for edge deficit eight. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.Catalogue.CatalogueWeightChecks

namespace AndresRezan.ConnectedCensus
open SimpleGraph
open scoped BigOperators

private theorem localFlag36 : localFast ([(0, 7), (1, 6), (2, 5), (3, 4), (4, 6), (4, 7), (5, 6), (5, 7)] : Labels 8) = true := by
  exact localFast_of_compact_witness ([(0, 7), (1, 6), (2, 5), (3, 4), (4, 6), (4, 7), (5, 6), (5, 7)] : Labels 8) [1, 0, 3, 2, 5, 4, 7, 6] (by decide +kernel)

private theorem weightFlag36 : entryWeight ⟨8, [(0, 7), (1, 6), (2, 5), (3, 4), (4, 6), (4, 7), (5, 6), (5, 7)]⟩ = (8, 8) := by
  exact entryWeight_of_local_true ([(0, 7), (1, 6), (2, 5), (3, 4), (4, 6), (4, 7), (5, 6), (5, 7)] : Labels 8) localFlag36 (edgeCount_of_oriented [(0, 7), (1, 6), (2, 5), (3, 4), (4, 6), (4, 7), (5, 6), (5, 7)] (by decide +kernel) (by decide +kernel))

private theorem localFlag37 : localFast ([(0, 3), (1, 2), (2, 7), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)] : Labels 8) = true := by
  exact localFast_of_compact_witness ([(0, 3), (1, 2), (2, 7), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)] : Labels 8) [1, 0, 3, 2, 4, 6, 5, 7] (by decide +kernel)

private theorem weightFlag37 : entryWeight ⟨8, [(0, 3), (1, 2), (2, 7), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)]⟩ = (8, 8) := by
  exact entryWeight_of_local_true ([(0, 3), (1, 2), (2, 7), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)] : Labels 8) localFlag37 (edgeCount_of_oriented [(0, 3), (1, 2), (2, 7), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)] (by decide +kernel) (by decide +kernel))

private theorem localFlag38 : localFast ([(0, 7), (1, 6), (2, 3), (2, 4), (3, 7), (4, 6), (5, 6), (5, 7)] : Labels 8) = true := by
  exact localFast_of_compact_witness ([(0, 7), (1, 6), (2, 3), (2, 4), (3, 7), (4, 6), (5, 6), (5, 7)] : Labels 8) [1, 0, 2, 4, 3, 5, 7, 6] (by decide +kernel)

private theorem weightFlag38 : entryWeight ⟨8, [(0, 7), (1, 6), (2, 3), (2, 4), (3, 7), (4, 6), (5, 6), (5, 7)]⟩ = (8, 8) := by
  exact entryWeight_of_local_true ([(0, 7), (1, 6), (2, 3), (2, 4), (3, 7), (4, 6), (5, 6), (5, 7)] : Labels 8) localFlag38 (edgeCount_of_oriented [(0, 7), (1, 6), (2, 3), (2, 4), (3, 7), (4, 6), (5, 6), (5, 7)] (by decide +kernel) (by decide +kernel))

private theorem localFlag39 : localFast ([(0, 7), (1, 7), (2, 3), (2, 4), (3, 6), (4, 5), (5, 7), (6, 7)] : Labels 8) = true := by
  exact localFast_of_compact_witness ([(0, 7), (1, 7), (2, 3), (2, 4), (3, 6), (4, 5), (5, 7), (6, 7)] : Labels 8) [1, 0, 2, 4, 3, 6, 5, 7] (by decide +kernel)

private theorem weightFlag39 : entryWeight ⟨8, [(0, 7), (1, 7), (2, 3), (2, 4), (3, 6), (4, 5), (5, 7), (6, 7)]⟩ = (8, 8) := by
  exact entryWeight_of_local_true ([(0, 7), (1, 7), (2, 3), (2, 4), (3, 6), (4, 5), (5, 7), (6, 7)] : Labels 8) localFlag39 (edgeCount_of_oriented [(0, 7), (1, 7), (2, 3), (2, 4), (3, 6), (4, 5), (5, 7), (6, 7)] (by decide +kernel) (by decide +kernel))

private theorem localFlag40 : localFast ([(0, 6), (1, 5), (2, 7), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)] : Labels 8) = true := by
  exact localFast_of_compact_witness ([(0, 6), (1, 5), (2, 7), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)] : Labels 8) [1, 0, 3, 2, 4, 6, 5, 7] (by decide +kernel)

private theorem weightFlag40 : entryWeight ⟨8, [(0, 6), (1, 5), (2, 7), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)]⟩ = (8, 8) := by
  exact entryWeight_of_local_true ([(0, 6), (1, 5), (2, 7), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)] : Labels 8) localFlag40 (edgeCount_of_oriented [(0, 6), (1, 5), (2, 7), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)] (by decide +kernel) (by decide +kernel))

private theorem localFlag41 : localFast ([(0, 7), (1, 7), (2, 6), (3, 6), (4, 6), (4, 7), (5, 6), (5, 7)] : Labels 8) = true := by
  exact localFast_of_compact_witness ([(0, 7), (1, 7), (2, 6), (3, 6), (4, 6), (4, 7), (5, 6), (5, 7)] : Labels 8) [1, 0, 3, 2, 5, 4, 6, 7] (by decide +kernel)

private theorem weightFlag41 : entryWeight ⟨8, [(0, 7), (1, 7), (2, 6), (3, 6), (4, 6), (4, 7), (5, 6), (5, 7)]⟩ = (8, 8) := by
  exact entryWeight_of_local_true ([(0, 7), (1, 7), (2, 6), (3, 6), (4, 6), (4, 7), (5, 6), (5, 7)] : Labels 8) localFlag41 (edgeCount_of_oriented [(0, 7), (1, 7), (2, 6), (3, 6), (4, 6), (4, 7), (5, 6), (5, 7)] (by decide +kernel) (by decide +kernel))

def rows36 : List Entry := [
  ⟨8, [(0, 7), (1, 6), (2, 5), (3, 4), (4, 6), (4, 7), (5, 6), (5, 7)]⟩,
  ⟨8, [(0, 3), (1, 2), (2, 7), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)]⟩,
  ⟨8, [(0, 7), (1, 6), (2, 3), (2, 4), (3, 7), (4, 6), (5, 6), (5, 7)]⟩,
  ⟨8, [(0, 7), (1, 7), (2, 3), (2, 4), (3, 6), (4, 5), (5, 7), (6, 7)]⟩,
  ⟨8, [(0, 6), (1, 5), (2, 7), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)]⟩,
  ⟨8, [(0, 7), (1, 7), (2, 6), (3, 6), (4, 6), (4, 7), (5, 6), (5, 7)]⟩]

def tags36 : List (ℕ × ℕ) := [(8, 2080), (8, 4432), (8, 1296), (8, 4432), (8, 5216), (8, 8352)]

def weights36 : List (ℕ × ℕ) := [(8, 8), (8, 8), (8, 8), (8, 8), (8, 8), (8, 8)]

theorem tags_eq36 : rows36.map degreeTag = tags36 := by rw [degreeTag_eq_by_list]; decide +kernel

theorem weights_eq36 : rows36.map entryWeight = weights36 := by
  simp only [rows36, weights36, List.map_cons, List.map_nil, weightFlag36, weightFlag37, weightFlag38, weightFlag39, weightFlag40, weightFlag41]

end AndresRezan.ConnectedCensus
