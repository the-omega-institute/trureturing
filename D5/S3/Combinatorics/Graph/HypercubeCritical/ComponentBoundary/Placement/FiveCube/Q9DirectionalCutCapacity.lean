/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9DirectionalCutCapacity
   generality: G
   mirror-B: none(waiver:covered-by-q9-inactive-contact-fibre-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Cube flips turn parity imbalance into directional cut capacity. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9SevenPureNumericalProfile

/-! The transverse cubic incidence equations imply cut inequalities. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9DirectionalCutCapacity

open Finset
open scoped BigOperators
open Q9MonochromaticProfiles (Mask maskFlip)
open Q9SevenPureNumericalProfile (Counts Admissible transverse_difference)

private theorem flip_twice : ∀ (p : Mask) (i : Fin 4), maskFlip (maskFlip p i) i = p := by
  decide +kernel

/-- Source masks whose flip leaves the cut. -/
def exits (S : Finset Mask) (i : Fin 4) : Finset Mask :=
  S.filter (fun p => maskFlip p i ∉ S)

/-- A cut can send only as many edges as the axis total, its chosen
vertices at source masks, or its opposite vertices at target masks. -/
def capacity (K : Counts) (c : Bool) (S : Finset Mask) (i : Fin 4) : ℕ :=
  min (K.direction c)
    (min (∑ p ∈ exits S i, K.chosen c p)
      (∑ p ∈ exits S i, K.opposite c (maskFlip p i)))

private theorem crossing_bound {K : Counts} {pure : Bool → Finset Mask}
    (h : Admissible K pure) (c : Bool) (S : Finset Mask) (i : Fin 4) :
    (∑ p ∈ S, K.transverse c p i) ≤
      (∑ p ∈ S, K.transverse c (maskFlip p i) i) + capacity K c S i := by
  let E : Mask ≃ Mask :=
    ⟨fun p => maskFlip p i, fun p => maskFlip p i, fun p => flip_twice p i,
      fun p => flip_twice p i⟩
  let I := S.filter (fun p => maskFlip p i ∈ S)
  have hmap : I.map E.toEmbedding = I := by
    apply eq_of_subset_of_card_le
    · intro q hq
      obtain ⟨p, hp, rfl⟩ := mem_map.mp hq
      obtain ⟨hp, hflip⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨hflip, by change maskFlip (maskFlip p i) i ∈ S; rwa [flip_twice]⟩
    · rw [card_map]
  have hcancel : (∑ p ∈ I, K.transverse c (maskFlip p i) i) =
      ∑ p ∈ I, K.transverse c p i := by
    change (∑ p ∈ I, K.transverse c (E p) i) = _
    calc
      _ = ∑ p ∈ I.map E.toEmbedding, K.transverse c p i :=
        (Finset.sum_map I E.toEmbedding (fun p => K.transverse c p i)).symm
      _ = _ := by rw [hmap]
  have hout := sum_filter_add_sum_filter_not S (fun p => maskFlip p i ∈ S)
    (fun p => K.transverse c p i)
  have hin := sum_filter_add_sum_filter_not S (fun p => maskFlip p i ∈ S)
    (fun p => K.transverse c (maskFlip p i) i)
  change (∑ p ∈ I, K.transverse c p i) + (∑ p ∈ exits S i, K.transverse c p i) = _ at hout
  change (∑ p ∈ I, K.transverse c (maskFlip p i) i) +
    (∑ p ∈ exits S i, K.transverse c (maskFlip p i) i) = _ at hin
  rw [hcancel] at hin
  have haxis : (∑ p ∈ exits S i, K.transverse c p i) ≤ K.direction c := by
    rw [← h.transverse_sum c i]
    exact sum_le_sum_of_subset (subset_univ _)
  have hsrc := sum_le_sum (s := exits S i) (fun p _ => h.edge_source c p i)
  have htgt := sum_le_sum (s := exits S i) (fun p _ => h.edge_target c p i)
  have hcap : (∑ p ∈ exits S i, K.transverse c p i) ≤ capacity K c S i :=
    le_min haxis (le_min hsrc htgt)
  omega

/-- Sum the cubic parity equations across an arbitrary mask cut. Flips
inside the cut cancel, and only the capacities of exits bound its imbalance. -/
theorem cut_bound {K : Counts} {pure : Bool → Finset Mask}
    (h : Admissible K pure) (c : Bool) (S : Finset Mask) :
    3 * (∑ p ∈ S, K.chosen c p) ≤
      3 * (∑ p ∈ S, K.opposite c p) + ∑ i : Fin 4, capacity K c S i := by
  have hdegree := sum_congr (s₁ := S) rfl (fun p _ => transverse_difference h c p)
  simp only [sum_add_distrib, ← mul_sum] at hdegree
  rw [sum_comm (s := S), sum_comm (s := S)] at hdegree
  have hbound := sum_le_sum (s := (univ : Finset (Fin 4)))
    (fun i _ => crossing_bound h c S i)
  rw [sum_add_distrib] at hbound
  omega

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9DirectionalCutCapacity
