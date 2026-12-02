/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9TwoHoleBank
   generality: G
   mirror-B: none(waiver:covered-by-q9-inactive-contact-fibre-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two missing chosen slots leave at most two opposite points in a subcubic five-axis fibre. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9NearlyFullBank
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9SevenPureFibreCapacity

/-! Opposite-parity capacity in a five-axis fibre with two holes. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9TwoHoleBank

open Finset
open BalancedCriticalSpectrum (Q flip flip_flip)
open BalancedCubeComponentBoundary (directions mem_directions flip_injective)
open Q9FibreTransverseDegree (parityBank)
open HuangThreeColumnIntegrality (neighbors common_neighbors_card_le_two)
open CoordinateHalves.BinaryCubeKernelSupport (cubeFinsetEquiv cubeFinsetEquiv_flip)
open private mem_parityBank from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FibreTransverseDegree
open private flip_same_fibre from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9InactiveContactFibre
open private parity_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9MinimumDistanceOperator
open private five_axis_parity_fibre_card from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ExposedFibreEdgeCapacity

open Classical in
/-- Each opposite point must see both holes. The two holes have at most two
common neighbours in the cube. -/
theorem opposite_card_le_two (S : Finset (Q 9)) (b : Bool) (z : Q 9) (e : Fin 5 ↪ Fin 9)
    (hdeg : ∀ x ∈ S, (directions S x).card ≤ 3)
    (hchosen : (parityBank S (univ.map e) z b).card = 14) :
    (parityBank S (univ.map e) z (!b)).card ≤ 2 := by
  let A := univ.map e
  let U := parityBank univ A z b
  let H := U.filter fun x => x ∉ S
  have hA : A.card = 5 := by simp [A]
  have hslots : U.card = 16 := five_axis_parity_fibre_card e z b
  have hfilter : U.filter (fun x => x ∈ S) = parityBank S A z b := by
    ext x
    simp only [U, mem_filter, mem_parityBank, mem_univ, true_and]
    tauto
  have hH := card_filter_add_card_filter_not (s := U) (fun x => x ∈ S)
  change (parityBank S A z b).card = 14 at hchosen
  rw [hfilter, hchosen, hslots] at hH
  change 14 + H.card = 16 at hH
  have htwo : H.card = 2 := by omega
  obtain ⟨u, v, huv, hpair⟩ := card_eq_two.mp htwo
  let E := cubeFinsetEquiv 9
  have hboth {y : Q 9} (hy : y ∈ parityBank S A z (!b)) :
      ∀ x ∈ H, E y ∈ neighbors (E x) := by
    obtain ⟨hyS, hyf, hyp⟩ := mem_parityBank.mp hy
    let K := A.filter fun i => flip y i ∉ S
    let G := A.filter fun i => flip y i ∈ S
    have hG : G ⊆ directions S y := fun i hi =>
      (mem_directions S y i).mpr (mem_filter.mp hi).2
    have hcap := (card_le_card hG).trans (hdeg y hyS)
    have hpart : G.card + K.card = 5 := by
      rw [← hA]
      exact card_filter_add_card_filter_not _
    have hsub : K.image (flip y) ⊆ H := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      obtain ⟨hiA, hiS⟩ := mem_filter.mp hi
      refine mem_filter.mpr ⟨mem_parityBank.mpr ⟨mem_univ _, ?_, ?_⟩, hiS⟩
      · exact fun j hj => (flip_same_fibre hiA j hj).trans (hyf j hj)
      · rw [parity_flip, hyp, Bool.not_not]
    have hcard : (K.image (flip y)).card = H.card := by
      rw [card_image_of_injective _ (flip_injective y)]
      have := card_le_card hsub
      rw [card_image_of_injective _ (flip_injective y)] at this
      omega
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp ((eq_of_subset_of_card_le hsub hcard.ge).symm ▸ hx)
    exact mem_image.mpr ⟨i, mem_univ _, by
      rw [← cubeFinsetEquiv_flip, BalancedCriticalSpectrum.flip_flip]⟩
  have hsub : (parityBank S A z (!b)).map E.toEmbedding ⊆ neighbors (E u) ∩ neighbors (E v) := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
    exact mem_inter.mpr ⟨hboth hy u (by simp [hpair]), hboth hy v (by simp [hpair])⟩
  simpa only [card_map] using
    (card_le_card hsub).trans (common_neighbors_card_le_two (fun he => huv (E.injective he)))

#print axioms opposite_card_le_two

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9TwoHoleBank
