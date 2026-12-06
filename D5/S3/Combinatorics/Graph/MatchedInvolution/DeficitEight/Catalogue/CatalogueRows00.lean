/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/Catalogue/CatalogueRows00
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/Catalogue/CatalogueRows00
   mirror-E: none(waiver:deficit-eight-mathematical-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.paper_deficit_eight; instance=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/Catalogue/CatalogueRows00.tags_eq0
   digest: Checked connected representatives and their weights form the catalogue for edge deficit eight. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.Catalogue.EightCatalogueRow

namespace AndresRezan.ConnectedCensus
open SimpleGraph
open scoped BigOperators

private theorem localFlag0 : localFast ([(0, 1)] : Labels 2) = false := by
  decide +kernel

private theorem weightFlag0 : entryWeight ⟨2, [(0, 1)]⟩ = (2, 4) := by
  unfold entryWeight
  dsimp only
  rw [localFlag0]
  decide +kernel

private theorem localFlag1 : localFast ([(0, 2), (1, 2)] : Labels 3) = true := by
  exact localFast_of_witness ([(0, 2), (1, 2)] : Labels 3) [1, 0, 2] (by decide +kernel)

private theorem weightFlag1 : entryWeight ⟨3, [(0, 2), (1, 2)]⟩ = (2, 3) := by
  unfold entryWeight
  dsimp only
  rw [localFlag1]
  decide +kernel

private theorem localFlag2 : localFast ([(0, 1), (0, 2), (1, 2)] : Labels 3) = false := by
  decide +kernel

private theorem weightFlag2 : entryWeight ⟨3, [(0, 1), (0, 2), (1, 2)]⟩ = (6, 6) := by
  unfold entryWeight
  dsimp only
  rw [localFlag2]
  decide +kernel

private theorem localFlag3 : localFast ([(0, 3), (1, 2), (2, 3)] : Labels 4) = false := by
  decide +kernel

private theorem weightFlag3 : entryWeight ⟨4, [(0, 3), (1, 2), (2, 3)]⟩ = (6, 8) := by
  unfold entryWeight
  dsimp only
  rw [localFlag3]
  decide +kernel

private theorem localFlag4 : localFast ([(0, 3), (1, 3), (2, 3)] : Labels 4) = false := by
  decide +kernel

private theorem weightFlag4 : entryWeight ⟨4, [(0, 3), (1, 3), (2, 3)]⟩ = (6, 8) := by
  unfold entryWeight
  dsimp only
  rw [localFlag4]
  decide +kernel

private theorem localFlag5 : localFast ([(0, 2), (0, 3), (1, 2), (1, 3)] : Labels 4) = true := by
  exact localFast_of_witness ([(0, 2), (0, 3), (1, 2), (1, 3)] : Labels 4) [0, 1, 3, 2] (by decide +kernel)

private theorem weightFlag5 : entryWeight ⟨4, [(0, 2), (0, 3), (1, 2), (1, 3)]⟩ = (4, 4) := by
  unfold entryWeight
  dsimp only
  rw [localFlag5]
  decide +kernel

def rows0 : List Entry := [
  ⟨2, [(0, 1)]⟩,
  ⟨3, [(0, 2), (1, 2)]⟩,
  ⟨3, [(0, 1), (0, 2), (1, 2)]⟩,
  ⟨4, [(0, 3), (1, 2), (2, 3)]⟩,
  ⟨4, [(0, 3), (1, 3), (2, 3)]⟩,
  ⟨4, [(0, 2), (0, 3), (1, 2), (1, 3)]⟩]

def tags0 : List (ℕ × ℕ) := [(2, 16), (3, 80), (3, 192), (4, 144), (4, 536), (4, 256)]

def weights0 : List (ℕ × ℕ) := [(2, 4), (2, 3), (6, 6), (6, 8), (6, 8), (4, 4)]

theorem tags_eq0 : rows0.map degreeTag = tags0 := by decide +kernel

theorem weights_eq0 : rows0.map entryWeight = weights0 := by
  simp only [rows0, weights0, List.map_cons, List.map_nil, weightFlag0, weightFlag1, weightFlag2, weightFlag3, weightFlag4, weightFlag5]

end AndresRezan.ConnectedCensus
