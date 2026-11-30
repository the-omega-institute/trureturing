/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9SevenPureNumericalProfile
   generality: G
   mirror-B: none(waiver:covered-by-q9-inactive-contact-fibre-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Transverse edge counts constrain both parity banks in each seven-pure layout. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9TransverseEdgeProfile
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9MonochromaticProfiles

/-! Integer constraints on the transverse four-cube of occupied banks. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9SevenPureNumericalProfile

open Finset
open scoped BigOperators
open Q9MonochromaticProfiles (Mask maskFlip)

def mixed (pure : Bool → Finset Mask) : Finset Mask :=
  univ \ (pure false ∪ pure true)

def exposed (pure : Bool → Finset Mask) (p : Mask) : Prop :=
  ∃ i : Fin 4, maskFlip p i ∈ mixed pure

structure Counts where
  chosen : Bool → Mask → ℕ
  opposite : Bool → Mask → ℕ
  free : Bool → Mask → ℕ
  transverse : Bool → Mask → Fin 4 → ℕ
  direction : Bool → ℕ

def Counts.totalChosen (K : Counts) (p : Mask) : ℕ :=
  K.chosen false p + K.chosen true p

def Counts.totalOpposite (K : Counts) (p : Mask) : ℕ :=
  K.opposite false p + K.opposite true p

def Counts.total (K : Counts) (p : Mask) : ℕ :=
  K.totalChosen p + K.totalOpposite p

def Counts.joint (K : Counts) (p : Mask) : ℕ :=
  K.totalChosen p + K.total p

def Counts.largeExposure (K : Counts) (pure : Bool → Finset Mask) (c : Bool) (p : Mask) : Prop :=
  p ∈ pure c ∧ ∃ i : Fin 4, maskFlip p i ∈ mixed pure ∧ K.chosen (!c) (maskFlip p i) = 5

structure Admissible (K : Counts) (pure : Bool → Finset Mask)
    (requireUniqueExposure : Bool := true) : Prop where
  direction_lower : ∀ c, 11 ≤ K.direction c
  direction_sum : K.direction false + K.direction true = 43
  chosen_sum : ∀ c, (∑ p : Mask, K.chosen c p) = 3 * K.direction c
  opposite_sum : ∀ c, (∑ p : Mask, K.opposite c p) = 3 * K.direction c
  free_sum : ∀ c, (∑ p : Mask, K.free c p) = 5 * K.direction c
  transverse_sum : ∀ c i, (∑ p : Mask, K.transverse c p i) = K.direction c
  chosen_degree : ∀ c p, K.free c p + (∑ i : Fin 4, K.transverse c p i) =
    3 * K.chosen c p
  opposite_degree : ∀ c p, K.free c p + (∑ i : Fin 4, K.transverse c (maskFlip p i) i) =
    3 * K.opposite c p
  edge_source : ∀ c p i, K.transverse c p i ≤ K.chosen c p
  edge_target : ∀ c p i, K.transverse c p i ≤ K.opposite c (maskFlip p i)
  edge_overlap : ∀ c p i,
    K.chosen c p + K.opposite c (maskFlip p i) ≤ 16 + K.transverse c p i
  pure_empty : ∀ c, ∀ p ∈ pure c, K.chosen (!c) p = 0
  pure_positive : ∀ c, ∀ p ∈ pure c, 0 < K.chosen c p
  mixed_positive : ∀ c, ∀ p ∈ mixed pure, 0 < K.chosen c p
  total_cap : ∀ p, K.total p ≤ 17
  mixed_cap : ∀ p ∈ mixed pure, K.joint p ≤ 21 ∧
    K.totalChosen p ≤ 6 ∧ K.chosen false p ≤ 5 ∧ K.chosen true p ≤ 5 ∧
    (1 < K.chosen false p → K.chosen true p ≤ 2) ∧
    (1 < K.chosen true p → K.chosen false p ≤ 2)
  mixed_five_free : ∀ c, ∀ p ∈ mixed pure, K.chosen c p = 5 → K.free c p ≤ 12
  exposed_pure : ∀ c, ∀ p ∈ pure c, exposed pure p →
    K.joint p ≤ 29 ∧ K.chosen c p ≤ 14
  interior_pure : ∀ c, ∀ p ∈ pure c, ¬ exposed pure p → K.joint p ≤ 30
  large_pure : ∀ c p, K.largeExposure pure c p → K.chosen c p ≤ 8
  one_large : if requireUniqueExposure then
    ∀ c d p q, K.largeExposure pure c p → K.largeExposure pure d q → p = q
    else True
  absent_opposite : ∀ c, ∀ p ∈ pure c,
    ((univ : Finset (Fin 4)).filter (fun i => maskFlip p i ∈ mixed pure)).card ≤ 2 →
    K.opposite (!c) p = 0
  midpoint_cap : ∀ p ∈ pure false, ∀ q ∈ pure true, ∀ r ∈ mixed pure,
    (∃ i : Fin 4, maskFlip r i = p) → (∃ i : Fin 4, maskFlip r i = q) →
      K.chosen false p + K.chosen true q + K.totalOpposite r ≤ 32 ∧
        K.joint p + K.joint r + K.joint q ≤ 76

/-- The two parity degree equations use the same free incidences. -/
theorem transverse_difference {K : Counts} {pure : Bool → Finset Mask}
    (h : Admissible K pure) (c : Bool) (p : Mask) :
    (∑ i : Fin 4, K.transverse c p i) + 3 * K.opposite c p =
      (∑ i : Fin 4, K.transverse c (maskFlip p i) i) + 3 * K.chosen c p := by
  have hc := h.chosen_degree c p
  have ho := h.opposite_degree c p
  omega

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9SevenPureNumericalProfile
