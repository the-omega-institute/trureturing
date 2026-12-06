/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/Catalogue/CatalogueRows24
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/Catalogue/CatalogueRows24
   mirror-E: none(waiver:deficit-eight-mathematical-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.paper_deficit_eight; instance=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/Catalogue/CatalogueRows24.tags_eq24
   digest: Checked connected representatives and their weights form the catalogue for edge deficit eight. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.Catalogue.EightCatalogueRow

namespace AndresRezan.ConnectedCensus
open SimpleGraph
open scoped BigOperators

private theorem localFlag24 : localFast ([(0, 1), (0, 6), (1, 6), (2, 3), (2, 5), (3, 5), (4, 5), (4, 6)] : Labels 7) = true := by
  exact localFast_of_witness ([(0, 1), (0, 6), (1, 6), (2, 3), (2, 5), (3, 5), (4, 5), (4, 6)] : Labels 7) [2, 3, 0, 1, 4, 6, 5] (by decide +kernel)

private theorem weightFlag24 : entryWeight ⟨7, [(0, 1), (0, 6), (1, 6), (2, 3), (2, 5), (3, 5), (4, 5), (4, 6)]⟩ = (8, 7) := by
  unfold entryWeight
  dsimp only
  rw [localFlag24]
  decide +kernel

private theorem localFlag25 : localFast ([(0, 3), (0, 6), (1, 2), (1, 6), (2, 5), (3, 5), (4, 5), (4, 6)] : Labels 7) = true := by
  exact localFast_of_witness ([(0, 3), (0, 6), (1, 2), (1, 6), (2, 5), (3, 5), (4, 5), (4, 6)] : Labels 7) [2, 3, 0, 1, 4, 6, 5] (by decide +kernel)

private theorem weightFlag25 : entryWeight ⟨7, [(0, 3), (0, 6), (1, 2), (1, 6), (2, 5), (3, 5), (4, 5), (4, 6)]⟩ = (8, 7) := by
  unfold entryWeight
  dsimp only
  rw [localFlag25]
  decide +kernel

private theorem localFlag26 : localFast ([(0, 1), (0, 2), (1, 6), (2, 5), (3, 5), (3, 6), (4, 5), (4, 6)] : Labels 7) = true := by
  exact localFast_of_witness ([(0, 1), (0, 2), (1, 6), (2, 5), (3, 5), (3, 6), (4, 5), (4, 6)] : Labels 7) [0, 2, 1, 3, 4, 6, 5] (by decide +kernel)

private theorem weightFlag26 : entryWeight ⟨7, [(0, 1), (0, 2), (1, 6), (2, 5), (3, 5), (3, 6), (4, 5), (4, 6)]⟩ = (8, 7) := by
  unfold entryWeight
  dsimp only
  rw [localFlag26]
  decide +kernel

private theorem localFlag27 : localFast ([(0, 4), (0, 5), (1, 2), (1, 3), (2, 6), (3, 6), (4, 6), (5, 6)] : Labels 7) = true := by
  exact localFast_of_witness ([(0, 4), (0, 5), (1, 2), (1, 3), (2, 6), (3, 6), (4, 6), (5, 6)] : Labels 7) [0, 1, 3, 2, 5, 4, 6] (by decide +kernel)

private theorem weightFlag27 : entryWeight ⟨7, [(0, 4), (0, 5), (1, 2), (1, 3), (2, 6), (3, 6), (4, 6), (5, 6)]⟩ = (8, 7) := by
  unfold entryWeight
  dsimp only
  rw [localFlag27]
  decide +kernel

private theorem localFlag28 : localFast ([(0, 4), (1, 3), (2, 5), (2, 6), (3, 5), (3, 6), (4, 5), (4, 6)] : Labels 7) = true := by
  exact localFast_of_witness ([(0, 4), (1, 3), (2, 5), (2, 6), (3, 5), (3, 6), (4, 5), (4, 6)] : Labels 7) [1, 0, 2, 4, 3, 6, 5] (by decide +kernel)

private theorem weightFlag28 : entryWeight ⟨7, [(0, 4), (1, 3), (2, 5), (2, 6), (3, 5), (3, 6), (4, 5), (4, 6)]⟩ = (8, 7) := by
  unfold entryWeight
  dsimp only
  rw [localFlag28]
  decide +kernel

private theorem localFlag29 : localFast ([(0, 5), (1, 4), (2, 5), (2, 6), (3, 4), (3, 6), (4, 6), (5, 6)] : Labels 7) = true := by
  exact localFast_of_witness ([(0, 5), (1, 4), (2, 5), (2, 6), (3, 4), (3, 6), (4, 6), (5, 6)] : Labels 7) [1, 0, 3, 2, 5, 4, 6] (by decide +kernel)

private theorem weightFlag29 : entryWeight ⟨7, [(0, 5), (1, 4), (2, 5), (2, 6), (3, 4), (3, 6), (4, 6), (5, 6)]⟩ = (8, 7) := by
  unfold entryWeight
  dsimp only
  rw [localFlag29]
  decide +kernel

def rows24 : List Entry := [
  ⟨7, [(0, 1), (0, 6), (1, 6), (2, 3), (2, 5), (3, 5), (4, 5), (4, 6)]⟩,
  ⟨7, [(0, 3), (0, 6), (1, 2), (1, 6), (2, 5), (3, 5), (4, 5), (4, 6)]⟩,
  ⟨7, [(0, 1), (0, 2), (1, 6), (2, 5), (3, 5), (3, 6), (4, 5), (4, 6)]⟩,
  ⟨7, [(0, 4), (0, 5), (1, 2), (1, 3), (2, 6), (3, 6), (4, 6), (5, 6)]⟩,
  ⟨7, [(0, 4), (1, 3), (2, 5), (2, 6), (3, 5), (3, 6), (4, 5), (4, 6)]⟩,
  ⟨7, [(0, 5), (1, 4), (2, 5), (2, 6), (3, 4), (3, 6), (4, 6), (5, 6)]⟩]

def tags24 : List (ℕ × ℕ) := [(7, 1344), (7, 1344), (7, 1344), (7, 4480), (7, 2128), (7, 5264)]

def weights24 : List (ℕ × ℕ) := [(8, 7), (8, 7), (8, 7), (8, 7), (8, 7), (8, 7)]

theorem tags_eq24 : rows24.map degreeTag = tags24 := by decide +kernel

theorem weights_eq24 : rows24.map entryWeight = weights24 := by
  simp only [rows24, weights24, List.map_cons, List.map_nil, weightFlag24, weightFlag25, weightFlag26, weightFlag27, weightFlag28, weightFlag29]

end AndresRezan.ConnectedCensus
