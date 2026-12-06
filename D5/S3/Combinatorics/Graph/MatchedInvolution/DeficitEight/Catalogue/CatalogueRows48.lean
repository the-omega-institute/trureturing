/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/Catalogue/CatalogueRows48
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/Catalogue/CatalogueRows48
   mirror-E: none(waiver:deficit-eight-mathematical-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.paper_deficit_eight; instance=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/Catalogue/CatalogueRows48.tags_eq48
   digest: Checked connected representatives and their weights form the catalogue for edge deficit eight. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.Catalogue.CatalogueWeightChecks

namespace AndresRezan.ConnectedCensus
open SimpleGraph
open scoped BigOperators

private theorem localFlag48 : localFast ([(0, 7), (1, 7), (2, 6), (3, 6), (4, 8), (5, 8), (6, 8), (7, 8)] : Labels 9) = true := by
  exact localFast_of_compact_witness ([(0, 7), (1, 7), (2, 6), (3, 6), (4, 8), (5, 8), (6, 8), (7, 8)] : Labels 9) [2, 3, 0, 1, 5, 4, 7, 6, 8] (by decide +kernel)

private theorem weightFlag48 : entryWeight ⟨9, [(0, 7), (1, 7), (2, 6), (3, 6), (4, 8), (5, 8), (6, 8), (7, 8)]⟩ = (8, 9) := by
  exact entryWeight_of_local_true ([(0, 7), (1, 7), (2, 6), (3, 6), (4, 8), (5, 8), (6, 8), (7, 8)] : Labels 9) localFlag48 (edgeCount_of_oriented [(0, 7), (1, 7), (2, 6), (3, 6), (4, 8), (5, 8), (6, 8), (7, 8)] (by decide +kernel) (by decide +kernel))

private theorem localFlag49 : localFast ([(0, 7), (1, 6), (2, 8), (3, 8), (4, 8), (5, 8), (6, 8), (7, 8)] : Labels 9) = true := by
  exact localFast_of_compact_witness ([(0, 7), (1, 6), (2, 8), (3, 8), (4, 8), (5, 8), (6, 8), (7, 8)] : Labels 9) [1, 0, 3, 2, 5, 4, 7, 6, 8] (by decide +kernel)

private theorem weightFlag49 : entryWeight ⟨9, [(0, 7), (1, 6), (2, 8), (3, 8), (4, 8), (5, 8), (6, 8), (7, 8)]⟩ = (8, 9) := by
  exact entryWeight_of_local_true ([(0, 7), (1, 6), (2, 8), (3, 8), (4, 8), (5, 8), (6, 8), (7, 8)] : Labels 9) localFlag49 (edgeCount_of_oriented [(0, 7), (1, 6), (2, 8), (3, 8), (4, 8), (5, 8), (6, 8), (7, 8)] (by decide +kernel) (by decide +kernel))

private theorem localFlag50 : localFast ([(0, 8), (1, 8), (2, 8), (3, 7), (4, 7), (5, 7), (6, 7), (6, 8)] : Labels 9) = true := by
  exact localFast_of_compact_witness ([(0, 8), (1, 8), (2, 8), (3, 7), (4, 7), (5, 7), (6, 7), (6, 8)] : Labels 9) [3, 4, 5, 0, 1, 2, 6, 8, 7] (by decide +kernel)

private theorem weightFlag50 : entryWeight ⟨9, [(0, 8), (1, 8), (2, 8), (3, 7), (4, 7), (5, 7), (6, 7), (6, 8)]⟩ = (8, 9) := by
  exact entryWeight_of_local_true ([(0, 8), (1, 8), (2, 8), (3, 7), (4, 7), (5, 7), (6, 7), (6, 8)] : Labels 9) localFlag50 (edgeCount_of_oriented [(0, 8), (1, 8), (2, 8), (3, 7), (4, 7), (5, 7), (6, 7), (6, 8)] (by decide +kernel) (by decide +kernel))

private theorem localFlag51 : localFast ([(0, 8), (1, 8), (2, 8), (3, 8), (4, 8), (5, 8), (6, 8), (7, 8)] : Labels 9) = true := by
  exact localFast_of_compact_witness ([(0, 8), (1, 8), (2, 8), (3, 8), (4, 8), (5, 8), (6, 8), (7, 8)] : Labels 9) [1, 0, 3, 2, 5, 4, 7, 6, 8] (by decide +kernel)

private theorem weightFlag51 : entryWeight ⟨9, [(0, 8), (1, 8), (2, 8), (3, 8), (4, 8), (5, 8), (6, 8), (7, 8)]⟩ = (8, 9) := by
  exact entryWeight_of_local_true ([(0, 8), (1, 8), (2, 8), (3, 8), (4, 8), (5, 8), (6, 8), (7, 8)] : Labels 9) localFlag51 (edgeCount_of_oriented [(0, 8), (1, 8), (2, 8), (3, 8), (4, 8), (5, 8), (6, 8), (7, 8)] (by decide +kernel) (by decide +kernel))

def rows48 : List Entry := [
  ⟨9, [(0, 7), (1, 7), (2, 6), (3, 6), (4, 8), (5, 8), (6, 8), (7, 8)]⟩,
  ⟨9, [(0, 7), (1, 6), (2, 8), (3, 8), (4, 8), (5, 8), (6, 8), (7, 8)]⟩,
  ⟨9, [(0, 8), (1, 8), (2, 8), (3, 7), (4, 7), (5, 7), (6, 7), (6, 8)]⟩,
  ⟨9, [(0, 8), (1, 8), (2, 8), (3, 8), (4, 8), (5, 8), (6, 8), (7, 8)]⟩]

def tags48 : List (ℕ × ℕ) := [(9, 5168), (9, 262320), (9, 8304), (9, 16777280)]

def weights48 : List (ℕ × ℕ) := [(8, 9), (8, 9), (8, 9), (8, 9)]

theorem tags_eq48 : rows48.map degreeTag = tags48 := by rw [degreeTag_eq_by_list]; decide +kernel

theorem weights_eq48 : rows48.map entryWeight = weights48 := by
  simp only [rows48, weights48, List.map_cons, List.map_nil, weightFlag48, weightFlag49, weightFlag50, weightFlag51]

end AndresRezan.ConnectedCensus
