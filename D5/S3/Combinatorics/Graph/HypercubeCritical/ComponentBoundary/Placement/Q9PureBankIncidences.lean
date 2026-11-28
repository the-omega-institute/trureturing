/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/Q9PureBankIncidences
   generality: G
   mirror-B: none(waiver:covered-by-q9-inactive-contact-fibre-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Archive.Sensitivity]
   utility: none
   digest: Reversing cube edges counts all incidences into a chosen parity bank. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FibreStarIncidence

/-! Count incidences into a chosen parity bank, grouped by the opposite endpoint. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9PureBankIncidences

open Finset
open scoped BigOperators
open BalancedCriticalSpectrum (Q)
open BalancedCubeComponentBoundary (directions)
open Q9IsotropicHuang (parity)
open private sum_free_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FibreStarIncidence
open private parity_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9MinimumDistanceOperator

/-- The number of coordinate directions from `y` into the chosen bank. -/
noncomputable def incoming (L : Finset (Q 9)) (y : Q 9) : ℕ :=
  (directions L y).card

open Classical in
/-- Every incidence out of the chosen bank is counted once at its opposite endpoint. -/
theorem three_mul_card_eq_sum_incoming (S L : Finset (Q 9)) (b : Bool)
    (hL : L ⊆ S) (hpar : ∀ x ∈ L, parity x = b)
    (hreg : ∀ x ∈ S, (directions S x).card = 3) :
    3 * L.card = ∑ y ∈ S.filter (fun y => parity y = !b), incoming L y := by
  let p : Q 9 → Prop := fun y => y ∈ S ∧ parity y = !b
  have hcount := sum_free_flip (L := L) (Y := univ) (A := univ)
    (fun _ _ _ _ => mem_univ _) p
  rw [← sum_filter] at hcount
  have hopposite : univ.filter p = S.filter (fun y => parity y = !b) := by
    ext y
    simp [p]
  calc
    3 * L.card = ∑ _x ∈ L, (3 : ℕ) := by simp [Nat.mul_comm]
    _ = ∑ x ∈ L, (univ.filter fun i => p (BalancedCriticalSpectrum.flip x i)).card := by
      apply sum_congr rfl
      intro x hx
      have hdirs :
          (univ.filter fun i => p (BalancedCriticalSpectrum.flip x i)) = directions S x := by
        ext i
        simp [p, parity_flip, hpar x hx]
      rw [hdirs, hreg x (hL hx)]
    _ = _ := by simpa only [hopposite, incoming, directions] using hcount

open Classical in
/-- Group the opposite endpoints by any projection into the four-cube. -/
theorem three_mul_card_eq_sum_incoming_by_project (S L : Finset (Q 9)) (b : Bool)
    (hL : L ⊆ S) (hpar : ∀ x ∈ L, parity x = b)
    (hreg : ∀ x ∈ S, (directions S x).card = 3) (project : Q 9 → Q 4) :
    3 * L.card =
      ∑ z : Q 4, ∑ y ∈ S.filter (fun y => parity y = !b ∧ project y = z), incoming L y := by
  rw [three_mul_card_eq_sum_incoming S L b hL hpar hreg]
  simpa only [filter_filter] using
    (sum_fiberwise (S.filter (fun y => parity y = !b)) project (incoming L)).symm

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9PureBankIncidences
