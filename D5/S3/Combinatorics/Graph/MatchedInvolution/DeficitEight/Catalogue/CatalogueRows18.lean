/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/Catalogue/CatalogueRows18
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/Catalogue/CatalogueRows18
   mirror-E: none(waiver:deficit-eight-mathematical-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.paper_deficit_eight; instance=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/Catalogue/CatalogueRows18.tags_eq18
   digest: Checked connected representatives and their weights form the catalogue for edge deficit eight. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.Catalogue.EightCatalogueRow

namespace AndresRezan.ConnectedCensus
open SimpleGraph
open scoped BigOperators

private theorem localFlag18 : localFast ([(0, 4), (0, 5), (1, 2), (1, 3), (2, 4), (2, 5), (3, 4), (3, 5)] : Labels 6) = true := by
  exact localFast_of_witness ([(0, 4), (0, 5), (1, 2), (1, 3), (2, 4), (2, 5), (3, 4), (3, 5)] : Labels 6) [0, 1, 3, 2, 5, 4] (by decide +kernel)

private theorem weightFlag18 : entryWeight ⟨6, [(0, 4), (0, 5), (1, 2), (1, 3), (2, 4), (2, 5), (3, 4), (3, 5)]⟩ = (8, 6) := by
  unfold entryWeight
  dsimp only
  rw [localFlag18]
  decide +kernel

private theorem localFlag19 : localFast ([(0, 4), (0, 5), (1, 4), (1, 5), (2, 4), (2, 5), (3, 4), (3, 5)] : Labels 6) = true := by
  exact localFast_of_witness ([(0, 4), (0, 5), (1, 4), (1, 5), (2, 4), (2, 5), (3, 4), (3, 5)] : Labels 6) [0, 1, 2, 3, 5, 4] (by decide +kernel)

private theorem weightFlag19 : entryWeight ⟨6, [(0, 4), (0, 5), (1, 4), (1, 5), (2, 4), (2, 5), (3, 4), (3, 5)]⟩ = (8, 6) := by
  unfold entryWeight
  dsimp only
  rw [localFlag19]
  decide +kernel

private theorem localFlag20 : localFast ([(0, 3), (1, 2), (2, 5), (3, 4), (4, 6), (5, 6)] : Labels 7) = true := by
  exact localFast_of_witness ([(0, 3), (1, 2), (2, 5), (3, 4), (4, 6), (5, 6)] : Labels 7) [1, 0, 3, 2, 5, 4, 6] (by decide +kernel)

private theorem weightFlag20 : entryWeight ⟨7, [(0, 3), (1, 2), (2, 5), (3, 4), (4, 6), (5, 6)]⟩ = (6, 7) := by
  unfold entryWeight
  dsimp only
  rw [localFlag20]
  decide +kernel

private theorem localFlag21 : localFast ([(0, 5), (1, 4), (2, 6), (3, 6), (4, 6), (5, 6)] : Labels 7) = true := by
  exact localFast_of_witness ([(0, 5), (1, 4), (2, 6), (3, 6), (4, 6), (5, 6)] : Labels 7) [1, 0, 3, 2, 5, 4, 6] (by decide +kernel)

private theorem weightFlag21 : entryWeight ⟨7, [(0, 5), (1, 4), (2, 6), (3, 6), (4, 6), (5, 6)]⟩ = (6, 7) := by
  unfold entryWeight
  dsimp only
  rw [localFlag21]
  decide +kernel

private theorem localFlag22 : localFast ([(0, 6), (1, 6), (2, 5), (3, 5), (4, 5), (4, 6)] : Labels 7) = true := by
  exact localFast_of_witness ([(0, 6), (1, 6), (2, 5), (3, 5), (4, 5), (4, 6)] : Labels 7) [2, 3, 0, 1, 4, 6, 5] (by decide +kernel)

private theorem weightFlag22 : entryWeight ⟨7, [(0, 6), (1, 6), (2, 5), (3, 5), (4, 5), (4, 6)]⟩ = (6, 7) := by
  unfold entryWeight
  dsimp only
  rw [localFlag22]
  decide +kernel

private theorem localFlag23 : localFast ([(0, 6), (1, 6), (2, 6), (3, 6), (4, 6), (5, 6)] : Labels 7) = true := by
  exact localFast_of_witness ([(0, 6), (1, 6), (2, 6), (3, 6), (4, 6), (5, 6)] : Labels 7) [1, 0, 3, 2, 5, 4, 6] (by decide +kernel)

private theorem weightFlag23 : entryWeight ⟨7, [(0, 6), (1, 6), (2, 6), (3, 6), (4, 6), (5, 6)]⟩ = (6, 7) := by
  unfold entryWeight
  dsimp only
  rw [localFlag23]
  decide +kernel

def rows18 : List Entry := [
  ⟨6, [(0, 4), (0, 5), (1, 2), (1, 3), (2, 4), (2, 5), (3, 4), (3, 5)]⟩,
  ⟨6, [(0, 4), (0, 5), (1, 4), (1, 5), (2, 4), (2, 5), (3, 4), (3, 5)]⟩,
  ⟨7, [(0, 3), (1, 2), (2, 5), (3, 4), (4, 6), (5, 6)]⟩,
  ⟨7, [(0, 5), (1, 4), (2, 6), (3, 6), (4, 6), (5, 6)]⟩,
  ⟨7, [(0, 6), (1, 6), (2, 5), (3, 5), (4, 5), (4, 6)]⟩,
  ⟨7, [(0, 6), (1, 6), (2, 6), (3, 6), (4, 6), (5, 6)]⟩]

def tags18 : List (ℕ × ℕ) := [(6, 2176), (6, 8448), (7, 336), (7, 4256), (7, 1120), (7, 262192)]

def weights18 : List (ℕ × ℕ) := [(8, 6), (8, 6), (6, 7), (6, 7), (6, 7), (6, 7)]

theorem tags_eq18 : rows18.map degreeTag = tags18 := by decide +kernel

theorem weights_eq18 : rows18.map entryWeight = weights18 := by
  simp only [rows18, weights18, List.map_cons, List.map_nil, weightFlag18, weightFlag19, weightFlag20, weightFlag21, weightFlag22, weightFlag23]

end AndresRezan.ConnectedCensus
