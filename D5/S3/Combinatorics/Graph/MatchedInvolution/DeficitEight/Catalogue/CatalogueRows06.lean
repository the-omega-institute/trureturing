/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/Catalogue/CatalogueRows06
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/Catalogue/CatalogueRows06
   mirror-E: none(waiver:deficit-eight-mathematical-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.paper_deficit_eight; instance=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/Catalogue/CatalogueRows06.weights_eq6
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

theorem weights_eq6 : rows6.map entryWeight = weights6 := by
  have localFlag6 : localFast ([(0, 3), (1, 2), (1, 3), (2, 3)] : Labels 4) = false := by
    decide +kernel
  have weightFlag6 : entryWeight ⟨4, [(0, 3), (1, 2), (1, 3), (2, 3)]⟩ = (8, 8) := by
    unfold entryWeight
    dsimp only
    rw [localFlag6]
    decide +kernel
  have localFlag7 : localFast ([(0, 3), (1, 2), (2, 4), (3, 4)] : Labels 5) = true := by
    exact localFast_of_witness ([(0, 3), (1, 2), (2, 4), (3, 4)] : Labels 5) [1, 0, 3, 2, 4] (by decide +kernel)
  have weightFlag7 : entryWeight ⟨5, [(0, 3), (1, 2), (2, 4), (3, 4)]⟩ = (4, 5) := by
    unfold entryWeight
    dsimp only
    rw [localFlag7]
    decide +kernel
  have localFlag8 : localFast ([(0, 3), (1, 4), (2, 4), (3, 4)] : Labels 5) = false := by
    decide +kernel
  have weightFlag8 : entryWeight ⟨5, [(0, 3), (1, 4), (2, 4), (3, 4)]⟩ = (8, 10) := by
    unfold entryWeight
    dsimp only
    rw [localFlag8]
    decide +kernel
  have localFlag9 : localFast ([(0, 4), (1, 4), (2, 4), (3, 4)] : Labels 5) = true := by
    exact localFast_of_witness ([(0, 4), (1, 4), (2, 4), (3, 4)] : Labels 5) [1, 0, 3, 2, 4] (by decide +kernel)
  have weightFlag9 : entryWeight ⟨5, [(0, 4), (1, 4), (2, 4), (3, 4)]⟩ = (4, 5) := by
    unfold entryWeight
    dsimp only
    rw [localFlag9]
    decide +kernel
  have localFlag10 : localFast ([(0, 3), (0, 4), (1, 3), (1, 4), (2, 3), (2, 4)] : Labels 5) = true := by
    exact localFast_of_witness ([(0, 3), (0, 4), (1, 3), (1, 4), (2, 3), (2, 4)] : Labels 5) [0, 1, 2, 4, 3] (by decide +kernel)
  have weightFlag10 : entryWeight ⟨5, [(0, 3), (0, 4), (1, 3), (1, 4), (2, 3), (2, 4)]⟩ = (6, 5) := by
    unfold entryWeight
    dsimp only
    rw [localFlag10]
    decide +kernel
  have localFlag11 : localFast ([(0, 3), (0, 4), (1, 2), (1, 4), (2, 4), (3, 4)] : Labels 5) = true := by
    exact localFast_of_witness ([(0, 3), (0, 4), (1, 2), (1, 4), (2, 4), (3, 4)] : Labels 5) [1, 0, 3, 2, 4] (by decide +kernel)
  have weightFlag11 : entryWeight ⟨5, [(0, 3), (0, 4), (1, 2), (1, 4), (2, 4), (3, 4)]⟩ = (6, 5) := by
    unfold entryWeight
    dsimp only
    rw [localFlag11]
    decide +kernel
  simp only [rows6, weights6, List.map_cons, List.map_nil, weightFlag6, weightFlag7, weightFlag8, weightFlag9, weightFlag10, weightFlag11]

end AndresRezan.ConnectedCensus
