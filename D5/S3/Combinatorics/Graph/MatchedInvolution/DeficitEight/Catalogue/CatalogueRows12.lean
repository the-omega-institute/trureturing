/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/Catalogue/CatalogueRows12
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/Catalogue/CatalogueRows12
   mirror-E: none(waiver:deficit-eight-mathematical-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.paper_deficit_eight; instance=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/Catalogue/CatalogueRows12.tags_eq12
   digest: Checked connected representatives and their weights form the catalogue for edge deficit eight. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.Catalogue.EightCatalogueRow

namespace AndresRezan.ConnectedCensus
open SimpleGraph
open scoped BigOperators

private theorem localFlag12 : localFast ([(0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 4), (3, 4)] : Labels 5) = true := by
  exact localFast_of_witness ([(0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 4), (3, 4)] : Labels 5) [1, 0, 3, 2, 4] (by decide +kernel)

private theorem weightFlag12 : entryWeight ⟨5, [(0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 4), (3, 4)]⟩ = (8, 5) := by
  unfold entryWeight
  dsimp only
  rw [localFlag12]
  decide +kernel

private theorem localFlag13 : localFast ([(0, 4), (0, 5), (1, 3), (1, 5), (2, 3), (2, 4)] : Labels 6) = true := by
  exact localFast_of_witness ([(0, 4), (0, 5), (1, 3), (1, 5), (2, 3), (2, 4)] : Labels 6) [0, 2, 1, 3, 5, 4] (by decide +kernel)

private theorem weightFlag13 : entryWeight ⟨6, [(0, 4), (0, 5), (1, 3), (1, 5), (2, 3), (2, 4)]⟩ = (6, 6) := by
  unfold entryWeight
  dsimp only
  rw [localFlag13]
  decide +kernel

private theorem localFlag14 : localFast ([(0, 5), (1, 5), (2, 3), (2, 4), (3, 5), (4, 5)] : Labels 6) = true := by
  exact localFast_of_witness ([(0, 5), (1, 5), (2, 3), (2, 4), (3, 5), (4, 5)] : Labels 6) [1, 0, 2, 4, 3, 5] (by decide +kernel)

private theorem weightFlag14 : entryWeight ⟨6, [(0, 5), (1, 5), (2, 3), (2, 4), (3, 5), (4, 5)]⟩ = (6, 6) := by
  unfold entryWeight
  dsimp only
  rw [localFlag14]
  decide +kernel

private theorem localFlag15 : localFast ([(0, 5), (1, 4), (2, 4), (2, 5), (3, 4), (3, 5)] : Labels 6) = true := by
  exact localFast_of_witness ([(0, 5), (1, 4), (2, 4), (2, 5), (3, 4), (3, 5)] : Labels 6) [1, 0, 2, 3, 5, 4] (by decide +kernel)

private theorem weightFlag15 : entryWeight ⟨6, [(0, 5), (1, 4), (2, 4), (2, 5), (3, 4), (3, 5)]⟩ = (6, 6) := by
  unfold entryWeight
  dsimp only
  rw [localFlag15]
  decide +kernel

private theorem localFlag16 : localFast ([(0, 3), (0, 4), (1, 4), (1, 5), (2, 3), (2, 5), (3, 5), (4, 5)] : Labels 6) = true := by
  exact localFast_of_witness ([(0, 3), (0, 4), (1, 4), (1, 5), (2, 3), (2, 5), (3, 5), (4, 5)] : Labels 6) [0, 2, 1, 4, 3, 5] (by decide +kernel)

private theorem weightFlag16 : entryWeight ⟨6, [(0, 3), (0, 4), (1, 4), (1, 5), (2, 3), (2, 5), (3, 5), (4, 5)]⟩ = (8, 6) := by
  unfold entryWeight
  dsimp only
  rw [localFlag16]
  decide +kernel

private theorem localFlag17 : localFast ([(0, 3), (0, 5), (1, 2), (1, 4), (2, 4), (2, 5), (3, 4), (3, 5)] : Labels 6) = true := by
  exact localFast_of_witness ([(0, 3), (0, 5), (1, 2), (1, 4), (2, 4), (2, 5), (3, 4), (3, 5)] : Labels 6) [1, 0, 3, 2, 5, 4] (by decide +kernel)

private theorem weightFlag17 : entryWeight ⟨6, [(0, 3), (0, 5), (1, 2), (1, 4), (2, 4), (2, 5), (3, 4), (3, 5)]⟩ = (8, 6) := by
  unfold entryWeight
  dsimp only
  rw [localFlag17]
  decide +kernel

def rows12 : List Entry := [
  ⟨5, [(0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 4), (3, 4)]⟩,
  ⟨6, [(0, 4), (0, 5), (1, 3), (1, 5), (2, 3), (2, 4)]⟩,
  ⟨6, [(0, 5), (1, 5), (2, 3), (2, 4), (3, 5), (4, 5)]⟩,
  ⟨6, [(0, 5), (1, 4), (2, 4), (2, 5), (3, 4), (3, 5)]⟩,
  ⟨6, [(0, 3), (0, 4), (1, 4), (1, 5), (2, 3), (2, 5), (3, 5), (4, 5)]⟩,
  ⟨6, [(0, 3), (0, 5), (1, 2), (1, 4), (2, 4), (2, 5), (3, 4), (3, 5)]⟩]

def tags12 : List (ℕ × ℕ) := [(5, 6144), (6, 384), (6, 4304), (6, 1168), (6, 5312), (6, 2176)]

def weights12 : List (ℕ × ℕ) := [(8, 5), (6, 6), (6, 6), (6, 6), (8, 6), (8, 6)]

theorem tags_eq12 : rows12.map degreeTag = tags12 := by decide +kernel

theorem weights_eq12 : rows12.map entryWeight = weights12 := by
  simp only [rows12, weights12, List.map_cons, List.map_nil, weightFlag12, weightFlag13, weightFlag14, weightFlag15, weightFlag16, weightFlag17]

end AndresRezan.ConnectedCensus
