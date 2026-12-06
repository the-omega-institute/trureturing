/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/Catalogue/CatalogueRows30
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/Catalogue/CatalogueRows30
   mirror-E: none(waiver:deficit-eight-mathematical-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.paper_deficit_eight; instance=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/Catalogue/CatalogueRows30.tags_eq30
   digest: Checked connected representatives and their weights form the catalogue for edge deficit eight. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.Catalogue.CatalogueWeightChecks

namespace AndresRezan.ConnectedCensus
open SimpleGraph
open scoped BigOperators

private theorem localFlag30 : localFast ([(0, 6), (1, 6), (2, 4), (2, 5), (3, 4), (3, 5), (4, 6), (5, 6)] : Labels 7) = true := by
  exact localFast_of_compact_witness ([(0, 6), (1, 6), (2, 4), (2, 5), (3, 4), (3, 5), (4, 6), (5, 6)] : Labels 7) [1, 0, 2, 3, 5, 4, 6] (by decide +kernel)

private theorem weightFlag30 : entryWeight ⟨7, [(0, 6), (1, 6), (2, 4), (2, 5), (3, 4), (3, 5), (4, 6), (5, 6)]⟩ = (8, 7) := by
  exact entryWeight_of_local_true ([(0, 6), (1, 6), (2, 4), (2, 5), (3, 4), (3, 5), (4, 6), (5, 6)] : Labels 7) localFlag30 (edgeCount_of_oriented [(0, 6), (1, 6), (2, 4), (2, 5), (3, 4), (3, 5), (4, 6), (5, 6)] (by decide +kernel) (by decide +kernel))

private theorem localFlag31 : localFast ([(0, 6), (1, 6), (2, 5), (2, 6), (3, 4), (3, 6), (4, 6), (5, 6)] : Labels 7) = true := by
  exact localFast_of_compact_witness ([(0, 6), (1, 6), (2, 5), (2, 6), (3, 4), (3, 6), (4, 6), (5, 6)] : Labels 7) [1, 0, 3, 2, 5, 4, 6] (by decide +kernel)

private theorem weightFlag31 : entryWeight ⟨7, [(0, 6), (1, 6), (2, 5), (2, 6), (3, 4), (3, 6), (4, 6), (5, 6)]⟩ = (8, 7) := by
  exact entryWeight_of_local_true ([(0, 6), (1, 6), (2, 5), (2, 6), (3, 4), (3, 6), (4, 6), (5, 6)] : Labels 7) localFlag31 (edgeCount_of_oriented [(0, 6), (1, 6), (2, 5), (2, 6), (3, 4), (3, 6), (4, 6), (5, 6)] (by decide +kernel) (by decide +kernel))

private theorem localFlag32 : localFast ([(0, 6), (1, 5), (2, 5), (2, 6), (3, 5), (3, 6), (4, 5), (4, 6)] : Labels 7) = true := by
  exact localFast_of_compact_witness ([(0, 6), (1, 5), (2, 5), (2, 6), (3, 5), (3, 6), (4, 5), (4, 6)] : Labels 7) [1, 0, 2, 3, 4, 6, 5] (by decide +kernel)

private theorem weightFlag32 : entryWeight ⟨7, [(0, 6), (1, 5), (2, 5), (2, 6), (3, 5), (3, 6), (4, 5), (4, 6)]⟩ = (8, 7) := by
  exact entryWeight_of_local_true ([(0, 6), (1, 5), (2, 5), (2, 6), (3, 5), (3, 6), (4, 5), (4, 6)] : Labels 7) localFlag32 (edgeCount_of_oriented [(0, 6), (1, 5), (2, 5), (2, 6), (3, 5), (3, 6), (4, 5), (4, 6)] (by decide +kernel) (by decide +kernel))

private theorem localFlag33 : localFast ([(0, 6), (0, 7), (1, 5), (1, 7), (2, 4), (2, 6), (3, 4), (3, 5)] : Labels 8) = true := by
  exact localFast_of_compact_witness ([(0, 6), (0, 7), (1, 5), (1, 7), (2, 4), (2, 6), (3, 4), (3, 5)] : Labels 8) [0, 2, 1, 3, 5, 4, 7, 6] (by decide +kernel)

private theorem weightFlag33 : entryWeight ⟨8, [(0, 6), (0, 7), (1, 5), (1, 7), (2, 4), (2, 6), (3, 4), (3, 5)]⟩ = (8, 8) := by
  exact entryWeight_of_local_true ([(0, 6), (0, 7), (1, 5), (1, 7), (2, 4), (2, 6), (3, 4), (3, 5)] : Labels 8) localFlag33 (edgeCount_of_oriented [(0, 6), (0, 7), (1, 5), (1, 7), (2, 4), (2, 6), (3, 4), (3, 5)] (by decide +kernel) (by decide +kernel))

private theorem localFlag34 : localFast ([(0, 7), (1, 6), (2, 5), (2, 7), (3, 4), (3, 7), (4, 6), (5, 6)] : Labels 8) = true := by
  exact localFast_of_compact_witness ([(0, 7), (1, 6), (2, 5), (2, 7), (3, 4), (3, 7), (4, 6), (5, 6)] : Labels 8) [1, 0, 4, 5, 2, 3, 7, 6] (by decide +kernel)

private theorem weightFlag34 : entryWeight ⟨8, [(0, 7), (1, 6), (2, 5), (2, 7), (3, 4), (3, 7), (4, 6), (5, 6)]⟩ = (8, 8) := by
  exact entryWeight_of_local_true ([(0, 7), (1, 6), (2, 5), (2, 7), (3, 4), (3, 7), (4, 6), (5, 6)] : Labels 8) localFlag34 (edgeCount_of_oriented [(0, 7), (1, 6), (2, 5), (2, 7), (3, 4), (3, 7), (4, 6), (5, 6)] (by decide +kernel) (by decide +kernel))

private theorem localFlag35 : localFast ([(0, 3), (1, 2), (2, 7), (3, 6), (4, 6), (4, 7), (5, 6), (5, 7)] : Labels 8) = true := by
  exact localFast_of_compact_witness ([(0, 3), (1, 2), (2, 7), (3, 6), (4, 6), (4, 7), (5, 6), (5, 7)] : Labels 8) [1, 0, 3, 2, 4, 5, 7, 6] (by decide +kernel)

private theorem weightFlag35 : entryWeight ⟨8, [(0, 3), (1, 2), (2, 7), (3, 6), (4, 6), (4, 7), (5, 6), (5, 7)]⟩ = (8, 8) := by
  exact entryWeight_of_local_true ([(0, 3), (1, 2), (2, 7), (3, 6), (4, 6), (4, 7), (5, 6), (5, 7)] : Labels 8) localFlag35 (edgeCount_of_oriented [(0, 3), (1, 2), (2, 7), (3, 6), (4, 6), (4, 7), (5, 6), (5, 7)] (by decide +kernel) (by decide +kernel))

def rows30 : List Entry := [
  ⟨7, [(0, 6), (1, 6), (2, 4), (2, 5), (3, 4), (3, 5), (4, 6), (5, 6)]⟩,
  ⟨7, [(0, 6), (1, 6), (2, 5), (2, 6), (3, 4), (3, 6), (4, 6), (5, 6)]⟩,
  ⟨7, [(0, 6), (1, 5), (2, 5), (2, 6), (3, 5), (3, 6), (4, 5), (4, 6)]⟩,
  ⟨8, [(0, 6), (0, 7), (1, 5), (1, 7), (2, 4), (2, 6), (3, 4), (3, 5)]⟩,
  ⟨8, [(0, 7), (1, 6), (2, 5), (2, 7), (3, 4), (3, 7), (4, 6), (5, 6)]⟩,
  ⟨8, [(0, 3), (1, 2), (2, 7), (3, 6), (4, 6), (4, 7), (5, 6), (5, 7)]⟩]

def tags30 : List (ℕ × ℕ) := [(7, 5264), (7, 262416), (7, 8400), (8, 512), (8, 1296), (8, 1296)]

def weights30 : List (ℕ × ℕ) := [(8, 7), (8, 7), (8, 7), (8, 8), (8, 8), (8, 8)]

theorem tags_eq30 : rows30.map degreeTag = tags30 := by rw [degreeTag_eq_by_list]; decide +kernel

theorem weights_eq30 : rows30.map entryWeight = weights30 := by
  simp only [rows30, weights30, List.map_cons, List.map_nil, weightFlag30, weightFlag31, weightFlag32, weightFlag33, weightFlag34, weightFlag35]

end AndresRezan.ConnectedCensus
