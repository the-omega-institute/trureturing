/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9OppositeStarBound
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Degree bounds at chosen vertices reduce the residual parity capacity. -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Tauto

/-! Partition the eligible opposite vertices into cells with occupancy caps.
Removing the stars of a few chosen vertices replaces their capacity by a degree bound. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9OppositeStarBound

open Finset
open scoped BigOperators

/-- Bound the vertices covered by chosen stars by their degree budget and
the uncovered vertices by the smaller of eligibility and cell capacity. -/
theorem card_le_degree_add_residual {α β ι : Type*}
    [DecidableEq β] [DecidableEq ι] [Fintype ι]
    (O E : Finset β) (X : Finset α) (neighbours : α → Finset β) (cell : β → ι)
    (cap : ι → ℕ) (degree : ℕ) (hOE : O ⊆ E)
    (hdeg : ∀ x ∈ X, (O ∩ neighbours x).card ≤ degree)
    (hcap : ∀ c, (O.filter fun y => cell y = c).card ≤ cap c) :
    let N := X.biUnion neighbours
    O.card ≤ X.card * degree +
      ∑ c : ι, min (cap c) (((E \ N).filter fun y => cell y = c).card) := by
  classical
  let N := X.biUnion neighbours
  have hInt : O ∩ N ⊆ X.biUnion (fun x => O ∩ neighbours x) := by
    intro y hy
    obtain ⟨ho, hn⟩ := mem_inter.mp hy
    obtain ⟨x, hx, hxy⟩ := mem_biUnion.mp hn
    exact mem_biUnion.mpr ⟨x, hx, mem_inter.mpr ⟨ho, hxy⟩⟩
  have hStars : (O ∩ N).card ≤ X.card * degree := calc
    _ ≤ (X.biUnion (fun x => O ∩ neighbours x)).card := card_le_card hInt
    _ ≤ ∑ x ∈ X, (O ∩ neighbours x).card := card_biUnion_le
    _ ≤ ∑ _x ∈ X, degree := sum_le_sum hdeg
    _ = _ := by simp
  have hOutside : O \ N ⊆ E \ N := fun y hy =>
    mem_sdiff.mpr ⟨hOE (mem_sdiff.mp hy).1, (mem_sdiff.mp hy).2⟩
  have hPartition :
      (O \ N).card = ∑ c : ι, ((O \ N).filter fun y => cell y = c).card :=
    card_eq_sum_card_fiberwise (f := cell) (fun _ _ => mem_univ _)
  have hRest : (O \ N).card ≤
      ∑ c : ι, min (cap c) (((E \ N).filter fun y => cell y = c).card) := by
    rw [hPartition]
    apply sum_le_sum
    intro c _
    exact le_min ((card_le_card (filter_subset_filter _ sdiff_subset)).trans (hcap c))
      (card_le_card (filter_subset_filter _ hOutside))
  have hcard := card_sdiff_add_card_eq_card (inter_subset_left : O ∩ N ⊆ O)
  have hdiff : O \ (O ∩ N) = O \ N := by
    ext y
    simp only [mem_sdiff, mem_inter]
    tauto
  rw [hdiff] at hcard
  change O.card ≤ X.card * degree +
    ∑ c : ι, min (cap c) (((E \ N).filter fun y => cell y = c).card)
  omega

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9OppositeStarBound
